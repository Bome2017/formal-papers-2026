module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel Gonzalez-Carriedo, Kiko Kawamura,
   Jonathan Leung, R. Dániel Prokaj, "On the revolving structure of the Lévy dragon and its
   linear transforms", arXiv:2606.05565, https://arxiv.org/abs/2606.05565. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_05565.RevolvingDefs

/-!
# Geometric Symmetry Axis of the Lévy Dragon

This module formalizes planar perpendicular bisectors, anti-conformal Euclidean line reflections,
reflection symmetry axes of subsets of $\mathbb{C}$, the bounding octagon of the Lévy dragon
$\Lambda$, explicit extreme points of $\Lambda$, and the existence and uniqueness of the reflection
symmetry axis of $\Lambda$ and its non-singular complex-affine images.

## Main declarations

- `bisectorLine`, `IsLineReflection`, `IsReflectionAxis`, `levyRefl`, `bisectorLine_zero_one`,
  `isLineReflection_levyRefl`, `levyRefl_levyF0`, `levyRefl_levyF1`, `levyRefl_image_levyDragon`,
  `isReflectionAxis_bisectorLine_levyDragon`: perpendicular bisectors, planar line reflections, the
  canonical reflection $z \mapsto 1 - \overline{z}$ across $\mathrm{Re}(z) = 1/2$, and reflection
  invariance of the Lévy dragon $\Lambda$.
- `levyOctagon`, `isClosed_levyOctagon`, `zero_mem_levyOctagon`, `mapsTo_levyF0_levyOctagon`,
  `mapsTo_levyF1_levyOctagon`, `levyDragon_subset_levyOctagon`, `zero_mem_levyDragon`,
  `one_mem_levyDragon`, `neg_I_mem_levyDragon`, `one_sub_I_mem_levyDragon`,
  `three_halves_mem_levyDragon`, `neg_half_mem_levyDragon`, `neg_half_sub_half_I_mem_levyDragon`,
  `three_halves_sub_half_I_mem_levyDragon`: forward-invariant bounding octagon of $\Lambda$ and
  membership of its extreme boundary points in $\Lambda$.
- `sq_sub_add_sq_sub_le_levyOctagon`, `sq_sub_add_sq_sub_eq_iff_levyOctagon`,
  `sq_sub_add_sq_sub_eq_pair_iff_levyOctagon`, `eq_levyRefl_of_isLineReflection_levyDragon`,
  `isReflectionAxis_levyDragon_iff`, `image_mul_add_bisectorLine`,
  `isReflectionAxis_image_mul_add_levyDragon_iff`: sharp squared-diameter bound $17/4$ on
  `levyOctagon`, uniqueness of the reflection symmetry axis of $\Lambda$ as the perpendicular
  bisector of $0$ and $1$, and equivariant transport to non-singular linear transforms
  $S(\Lambda) = \lambda \Lambda + \tau$.

## Source correspondence

- Section 3 (Geometric characterization of linear transformations of $\Lambda$, supporting the axis
  of symmetry characterization in Theorem 3.4): `bisectorLine`, `IsLineReflection`,
  `IsReflectionAxis`, `levyRefl`, `levyRefl_image_levyDragon`, `levyOctagon`,
  `levyDragon_subset_levyOctagon`, `eq_levyRefl_of_isLineReflection_levyDragon`,
  `isReflectionAxis_levyDragon_iff`, `isReflectionAxis_image_mul_add_levyDragon_iff`,
  `zero_mem_bisectorLine_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_05565

section BisectorAndLineReflection

open Set

private lemma dist_sq_eq_re_im (z w : ℂ) :
    dist z w ^ 2 = (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 := by
  rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im]
  ring

/-- The perpendicular bisector of $a, b \in \mathbb{C}$, defined as the set of points in
$\mathbb{C}$ equidistant from $a$ and $b$. -/
def bisectorLine (a b : ℂ) : Set ℂ :=
  {z : ℂ | dist z a = dist z b}

/-- Definitional equality for `bisectorLine`. -/
lemma bisectorLine_def (a b : ℂ) :
    bisectorLine a b = {z : ℂ | dist z a = dist z b} :=
  rfl

/-- Membership characterization for `bisectorLine`. -/
@[simp, grind =]
lemma mem_bisectorLine_iff {a b z : ℂ} :
    z ∈ bisectorLine a b ↔ dist z a = dist z b :=
  Iff.rfl

/-- Symmetry of `bisectorLine` in its two endpoints. -/
lemma bisectorLine_comm (a b : ℂ) : bisectorLine a b = bisectorLine b a := by
  ext z
  simp [eq_comm]

/-- The origin belongs to `bisectorLine a b` if and only if $\|a\| = \|b\|$. -/
theorem zero_mem_bisectorLine_iff {a b : ℂ} :
    (0 : ℂ) ∈ bisectorLine a b ↔ ‖a‖ = ‖b‖ := by
  simp [dist_zero_left]

/-- A map $\sigma : \mathbb{C} \to \mathbb{C}$ is a planar Euclidean reflection across a set
$L \subseteq \mathbb{C}$ if $\sigma(z) = u \overline{z} + c$ for some $u, c \in \mathbb{C}$ with
$\|u\| = 1$, $\sigma$ is an involution, and $L$ is the fixed-point locus of $\sigma$. -/
def IsLineReflection (σ : ℂ → ℂ) (L : Set ℂ) : Prop :=
  (∃ u c : ℂ, ‖u‖ = 1 ∧ (∀ z : ℂ, σ z = u * star z + c) ∧ (∀ z : ℂ, σ (σ z) = z)) ∧
    L = {z : ℂ | σ z = z}

/-- Definitional equality for `IsLineReflection`. -/
lemma isLineReflection_def (σ : ℂ → ℂ) (L : Set ℂ) :
    IsLineReflection σ L =
      ((∃ u c : ℂ, ‖u‖ = 1 ∧ (∀ z : ℂ, σ z = u * star z + c) ∧ (∀ z : ℂ, σ (σ z) = z)) ∧
        L = {z : ℂ | σ z = z}) :=
  rfl

/-- Simp characterization of `IsLineReflection`. -/
@[simp, grind =]
lemma isLineReflection_iff {σ : ℂ → ℂ} {L : Set ℂ} :
    IsLineReflection σ L ↔
      (∃ u c : ℂ, ‖u‖ = 1 ∧ (∀ z : ℂ, σ z = u * star z + c) ∧ (∀ z : ℂ, σ (σ z) = z)) ∧
        L = {z : ℂ | σ z = z} :=
  Iff.rfl

/-- Every planar line reflection is an involution. -/
lemma IsLineReflection.involutive {σ : ℂ → ℂ} {L : Set ℂ} (h : IsLineReflection σ L) :
    Function.Involutive σ :=
  h.1.choose_spec.choose_spec.2.2

/-- Every planar line reflection is bijective. -/
lemma IsLineReflection.bijective {σ : ℂ → ℂ} {L : Set ℂ} (h : IsLineReflection σ L) :
    Function.Bijective σ :=
  h.involutive.bijective

/-- Fixed-point characterization of membership in the axis $L$ of `IsLineReflection σ L`. -/
lemma IsLineReflection.mem_iff {σ : ℂ → ℂ} {L : Set ℂ} (h : IsLineReflection σ L) {z : ℂ} :
    z ∈ L ↔ σ z = z := by
  rw [h.2, Set.mem_ofPred_eq]

/-- Every planar line reflection preserves Euclidean distances on $\mathbb{C}$. -/
theorem IsLineReflection.dist_eq {σ : ℂ → ℂ} {L : Set ℂ} (h : IsLineReflection σ L)
    (z w : ℂ) :
    dist (σ z) (σ w) = dist z w := by
  rcases h.1 with ⟨u, c, hu, hσ, _⟩
  rw [Complex.dist_eq, Complex.dist_eq, hσ z, hσ w]
  have hsub : (u * star z + c) - (u * star w + c) = u * star (z - w) := by
    rw [star_sub]
    ring
  rw [hsub, norm_mul, hu, one_mul, norm_star]

/-- Every planar line reflection is an isometry of $\mathbb{C}$. -/
theorem IsLineReflection.isometry {σ : ℂ → ℂ} {L : Set ℂ} (h : IsLineReflection σ L) :
    Isometry σ :=
  Isometry.of_dist_eq h.dist_eq

/-- Every planar line reflection is continuous on $\mathbb{C}$. -/
theorem IsLineReflection.continuous {σ : ℂ → ℂ} {L : Set ℂ} (h : IsLineReflection σ L) :
    Continuous σ :=
  h.isometry.continuous

/-- No planar line reflection equals the identity: every `IsLineReflection σ L` moves at least one
point of $\mathbb{C}$. -/
theorem IsLineReflection.exists_ne {σ : ℂ → ℂ} {L : Set ℂ} (h : IsLineReflection σ L) :
    ∃ z₀ : ℂ, σ z₀ ≠ z₀ := by
  by_contra h_all
  push Not at h_all
  rcases h.1 with ⟨u, c, _, hσ, _⟩
  have hc : c = 0 := by
    have h0 := h_all 0
    rw [hσ 0, star_zero, mul_zero, zero_add] at h0
    exact h0
  have hu : u = 1 := by
    have h1 := h_all 1
    rw [hσ 1, hc, star_one, mul_one, add_zero] at h1
    exact h1
  have hI := h_all Complex.I
  rw [hσ Complex.I, hu, hc, Complex.star_def, Complex.conj_I, one_mul, add_zero] at hI
  have him := congr_arg Complex.im hI
  simp at him
  norm_num at him

/-- A subset $L \subseteq \mathbb{C}$ is a reflection symmetry axis of $F \subseteq \mathbb{C}$ if
there exists a planar line reflection $\sigma$ across $L$ satisfying $\sigma(F) = F$. -/
def IsReflectionAxis (L F : Set ℂ) : Prop :=
  ∃ σ : ℂ → ℂ, IsLineReflection σ L ∧ σ '' F = F

/-- Definitional equality for `IsReflectionAxis`. -/
lemma isReflectionAxis_def (L F : Set ℂ) :
    IsReflectionAxis L F = (∃ σ : ℂ → ℂ, IsLineReflection σ L ∧ σ '' F = F) :=
  rfl

/-- Simp characterization of `IsReflectionAxis`. -/
@[simp, grind =]
lemma isReflectionAxis_iff {L F : Set ℂ} :
    IsReflectionAxis L F ↔ ∃ σ : ℂ → ℂ, IsLineReflection σ L ∧ σ '' F = F :=
  Iff.rfl

/-- The canonical reflection $\sigma_0(z) = 1 - \overline{z}$ across the vertical line
$\mathrm{Re}(z) = 1/2$. -/
noncomputable def levyRefl (z : ℂ) : ℂ :=
  1 - star z

/-- Definitional equality for `levyRefl`. -/
lemma levyRefl_def : levyRefl = fun z : ℂ ↦ 1 - star z :=
  rfl

/-- Pointwise evaluation of `levyRefl`. -/
@[simp, grind =]
lemma levyRefl_apply (z : ℂ) : levyRefl z = 1 - star z :=
  rfl

/-- Real part of `levyRefl z`. -/
lemma levyRefl_re (z : ℂ) : (levyRefl z).re = 1 - z.re := by
  simp

/-- Imaginary part of `levyRefl z`. -/
lemma levyRefl_im (z : ℂ) : (levyRefl z).im = z.im := by
  simp

/-- `levyRefl` is an involution on $\mathbb{C}$. -/
lemma levyRefl_levyRefl (z : ℂ) : levyRefl (levyRefl z) = z := by
  rw [levyRefl_apply, levyRefl_apply, star_sub, star_one, star_star]
  ring

/-- The perpendicular bisector of $0$ and $1$ is the vertical line
$\{z \in \mathbb{C} \mid \mathrm{Re}(z) = 1/2\}$. -/
theorem bisectorLine_zero_one :
    bisectorLine 0 1 = {z : ℂ | z.re = 1 / 2} := by
  ext z
  rw [mem_bisectorLine_iff, Set.mem_ofPred_eq, ← sq_eq_sq₀ dist_nonneg dist_nonneg,
    dist_sq_eq_re_im, dist_sq_eq_re_im]
  simp only [Complex.zero_re, Complex.zero_im, Complex.one_re, Complex.one_im, sub_zero]
  constructor <;> intro h <;> linarith

/-- `levyRefl` is a planar line reflection across `bisectorLine 0 1`. -/
theorem isLineReflection_levyRefl : IsLineReflection levyRefl (bisectorLine 0 1) := by
  refine ⟨⟨-1, 1, by simp, fun z ↦ by rw [levyRefl_apply]; ring, levyRefl_levyRefl⟩, ?_⟩
  rw [bisectorLine_zero_one]
  ext z
  simp only [Set.mem_ofPred_eq, Complex.ext_iff, levyRefl_re, levyRefl_im, and_true]
  constructor <;> intro h <;> linarith

/-- `levyRefl` conjugates `levyF0` to `levyF1`:
$\sigma_0(f_0(z)) = f_1(\sigma_0(z))$. -/
theorem levyRefl_levyF0 (z : ℂ) : levyRefl (levyF0 z) = levyF1 (levyRefl z) := by
  rw [levyRefl_apply, levyF0_apply, levyF1_apply, levyRefl_apply]
  apply Complex.ext <;> simp <;> ring

/-- `levyRefl` conjugates `levyF1` to `levyF0`:
$\sigma_0(f_1(z)) = f_0(\sigma_0(z))$. -/
theorem levyRefl_levyF1 (z : ℂ) : levyRefl (levyF1 z) = levyF0 (levyRefl z) := by
  have h := levyRefl_levyF0 (levyRefl z)
  rw [levyRefl_levyRefl] at h
  have h2 := congr_arg levyRefl h
  rwa [levyRefl_levyRefl, eq_comm] at h2

/-- The Lévy dragon $\Lambda$ is invariant under `levyRefl`:
$\sigma_0(\Lambda) = \Lambda$. -/
theorem levyRefl_image_levyDragon : levyRefl '' levyDragon = levyDragon := by
  refine eq_levyDragon_of_isCompact_fixed (nonempty_levyDragon.image levyRefl)
    (isCompact_levyDragon.image isLineReflection_levyRefl.continuous) ?_
  calc
    levyRefl '' levyDragon
        = levyRefl '' (levyF0 '' levyDragon ∪ levyF1 '' levyDragon) := by
          conv_lhs => rw [levyDragon_eq_union]
    _ = levyRefl '' (levyF0 '' levyDragon) ∪ levyRefl '' (levyF1 '' levyDragon) :=
          image_union _ _ _
    _ = levyF1 '' (levyRefl '' levyDragon) ∪ levyF0 '' (levyRefl '' levyDragon) := by
          simp only [image_image, levyRefl_levyF0, levyRefl_levyF1]
    _ = levyF0 '' (levyRefl '' levyDragon) ∪ levyF1 '' (levyRefl '' levyDragon) :=
          union_comm _ _

/-- The perpendicular bisector `bisectorLine 0 1` is a reflection symmetry axis of `levyDragon`. -/
theorem isReflectionAxis_bisectorLine_levyDragon :
    IsReflectionAxis (bisectorLine 0 1) levyDragon :=
  ⟨levyRefl, isLineReflection_levyRefl, levyRefl_image_levyDragon⟩

end BisectorAndLineReflection

section BoundingOctagonAndExtremePoints

open Set

/-- Compact convex octagon bounding the Lévy dragon $\Lambda$ in $\mathbb{C}$. -/
def levyOctagon : Set ℂ :=
  {z : ℂ | z.re ≤ 3 / 2 ∧ z.re + z.im ≤ 3 / 2 ∧ z.im ≤ 1 / 4 ∧ z.im - z.re ≤ 1 / 2 ∧
    -z.re ≤ 1 / 2 ∧ -z.re - z.im ≤ 1 ∧ -z.im ≤ 1 ∧ z.re - z.im ≤ 2}

/-- Definitional equality for `levyOctagon`. -/
lemma levyOctagon_def :
    levyOctagon =
      {z : ℂ | z.re ≤ 3 / 2 ∧ z.re + z.im ≤ 3 / 2 ∧ z.im ≤ 1 / 4 ∧ z.im - z.re ≤ 1 / 2 ∧
        -z.re ≤ 1 / 2 ∧ -z.re - z.im ≤ 1 ∧ -z.im ≤ 1 ∧ z.re - z.im ≤ 2} :=
  rfl

/-- Membership characterization for `levyOctagon`. -/
@[simp, grind =]
lemma mem_levyOctagon_iff {z : ℂ} :
    z ∈ levyOctagon ↔
      z.re ≤ 3 / 2 ∧ z.re + z.im ≤ 3 / 2 ∧ z.im ≤ 1 / 4 ∧ z.im - z.re ≤ 1 / 2 ∧
        -z.re ≤ 1 / 2 ∧ -z.re - z.im ≤ 1 ∧ -z.im ≤ 1 ∧ z.re - z.im ≤ 2 :=
  Iff.rfl

/-- `levyOctagon` is a closed subset of $\mathbb{C}$. -/
theorem isClosed_levyOctagon : IsClosed levyOctagon := by
  have hre : Continuous Complex.re := Complex.continuous_re
  have him : Continuous Complex.im := Complex.continuous_im
  refine (isClosed_le hre continuous_const).inter <|
    (isClosed_le (hre.add him) continuous_const).inter <|
    (isClosed_le him continuous_const).inter <|
    (isClosed_le (him.sub hre) continuous_const).inter <|
    (isClosed_le hre.neg continuous_const).inter <|
    (isClosed_le (hre.neg.sub him) continuous_const).inter <|
    (isClosed_le him.neg continuous_const).inter <|
    isClosed_le (hre.sub him) continuous_const

/-- The origin $0 \in \mathbb{C}$ belongs to `levyOctagon`. -/
theorem zero_mem_levyOctagon : (0 : ℂ) ∈ levyOctagon := by
  simp only [mem_levyOctagon_iff, Complex.zero_re, Complex.zero_im]
  norm_num

/-- `levyOctagon` is mapped into itself by `levyRefl`. -/
lemma mapsTo_levyRefl_levyOctagon : MapsTo levyRefl levyOctagon levyOctagon := by
  intro z hz
  rw [mem_levyOctagon_iff] at hz ⊢
  rcases hz with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  rw [levyRefl_re, levyRefl_im]
  refine ⟨by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith⟩

/-- The first IFS branch `levyF0` maps `levyOctagon` into itself. -/
theorem mapsTo_levyF0_levyOctagon : MapsTo levyF0 levyOctagon levyOctagon := by
  intro z hz
  rw [mem_levyOctagon_iff] at hz ⊢
  rcases hz with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  have hre : (levyF0 z).re = (z.re + z.im) / 2 := by
    rw [levyF0_apply]
    simp
    ring
  have him : (levyF0 z).im = (z.im - z.re) / 2 := by
    rw [levyF0_apply]
    simp
    ring
  rw [hre, him]
  refine ⟨by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith⟩

/-- The second IFS branch `levyF1` maps `levyOctagon` into itself. -/
theorem mapsTo_levyF1_levyOctagon : MapsTo levyF1 levyOctagon levyOctagon := by
  intro z hz
  have hsym : levyF1 z = levyRefl (levyF0 (levyRefl z)) := by
    rw [levyRefl_levyF0, levyRefl_levyRefl]
  rw [hsym]
  exact mapsTo_levyRefl_levyOctagon
    (mapsTo_levyF0_levyOctagon (mapsTo_levyRefl_levyOctagon hz))

/-- The Lévy dragon $\Lambda$ is contained in `levyOctagon`. -/
theorem levyDragon_subset_levyOctagon : levyDragon ⊆ levyOctagon := by
  rw [levyDragon_def, levyDragonCompact_def]
  refine Dynamics.attractor_subset_of_mapsTo isHyperbolicIFS_levyIFS
    isClosed_levyOctagon ⟨0, zero_mem_levyOctagon⟩ fun i ↦ ?_
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · simpa only [levyIFS_zero] using mapsTo_levyF0_levyOctagon
  · simpa only [levyIFS_one] using mapsTo_levyF1_levyOctagon

/-- Forward invariance of `levyDragon` under `levyF0`. -/
lemma levyF0_mem_levyDragon {z : ℂ} (hz : z ∈ levyDragon) : levyF0 z ∈ levyDragon := by
  rw [levyDragon_eq_union]
  exact Or.inl ⟨z, hz, rfl⟩

/-- Forward invariance of `levyDragon` under `levyF1`. -/
lemma levyF1_mem_levyDragon {z : ℂ} (hz : z ∈ levyDragon) : levyF1 z ∈ levyDragon := by
  rw [levyDragon_eq_union]
  exact Or.inr ⟨z, hz, rfl⟩

/-- The endpoint $0$ belongs to `levyDragon`. -/
theorem zero_mem_levyDragon : (0 : ℂ) ∈ levyDragon := by
  let ω₀ : ℕ → Fin 2 := fun _ ↦ 0
  have hprep : Dynamics.seqPrepend 0 ω₀ = ω₀ := by
    ext n
    cases n <;> rfl
  have hfix : levyProj ω₀ = levyF0 (levyProj ω₀) := by
    conv_lhs => rw [← hprep]
    exact levyProj_seqPrepend_zero ω₀
  rw [levyF0_apply] at hfix
  have hmul : ((1 + Complex.I) / 2) * levyProj ω₀ = 0 := by
    linear_combination hfix
  have hne : ((1 + Complex.I) / 2 : ℂ) ≠ 0 :=
    div_ne_zero one_add_I_ne_zero two_ne_zero
  have hz : levyProj ω₀ = 0 := (mul_eq_zero.mp hmul).resolve_left hne
  exact hz ▸ levyProj_mem_levyDragon ω₀

/-- The endpoint $1$ belongs to `levyDragon`. -/
theorem one_mem_levyDragon : (1 : ℂ) ∈ levyDragon := by
  have h1 : levyRefl 0 = 1 := by simp [levyRefl_apply]
  rw [← levyRefl_image_levyDragon]
  exact ⟨0, zero_mem_levyDragon, h1⟩

/-- The extreme point $-i$ belongs to `levyDragon`. -/
theorem neg_I_mem_levyDragon : -Complex.I ∈ levyDragon := by
  let ω₀₁ : ℕ → Fin 2 := fun n ↦ if n % 2 = 0 then 0 else 1
  have hprep : Dynamics.seqPrepend 0 (Dynamics.seqPrepend 1 ω₀₁) = ω₀₁ := by
    funext n
    rcases n with _ | _ | k
    · rfl
    · rfl
    · change Dynamics.seqPrepend 0 (Dynamics.seqPrepend 1 ω₀₁) (k + 2) = ω₀₁ (k + 2)
      rw [Dynamics.seqPrepend_succ, Dynamics.seqPrepend_succ]
      simp only [ω₀₁, Nat.add_mod_right]
  have hfix : levyProj ω₀₁ = levyF0 (levyF1 (levyProj ω₀₁)) := by
    conv_lhs => rw [← hprep]
    rw [levyProj_seqPrepend_zero, levyProj_seqPrepend_one]
  rw [levyF0_apply, levyF1_apply] at hfix
  have hlin : levyProj ω₀₁ = (1 / 2 : ℂ) * levyProj ω₀₁ - Complex.I / 2 := by
    calc
      levyProj ω₀₁
          = ((1 - Complex.I) / 2) *
              (((1 + Complex.I) / 2) * levyProj ω₀₁ + (1 - Complex.I) / 2) := hfix
      _ = ((1 - Complex.I ^ 2) / 4) * levyProj ω₀₁ +
            (1 - 2 * Complex.I + Complex.I ^ 2) / 4 := by ring
      _ = (1 / 2 : ℂ) * levyProj ω₀₁ - Complex.I / 2 := by
            rw [Complex.I_sq]
            ring
  have hz : levyProj ω₀₁ = -Complex.I := by
    linear_combination 2 * hlin
  exact hz ▸ levyProj_mem_levyDragon ω₀₁

/-- The extreme point $1 - i$ belongs to `levyDragon`. -/
theorem one_sub_I_mem_levyDragon : (1 - Complex.I : ℂ) ∈ levyDragon := by
  have hval : levyF1 (-Complex.I) = 1 - Complex.I := by
    rw [levyF1_apply]
    calc
      ((1 + Complex.I) / 2) * (-Complex.I) + (1 - Complex.I) / 2
          = (-Complex.I - Complex.I ^ 2) / 2 + (1 - Complex.I) / 2 := by ring
      _ = 1 - Complex.I := by rw [Complex.I_sq]; ring
  exact hval ▸ levyF1_mem_levyDragon neg_I_mem_levyDragon

/-- The extreme point $3/2 - i/2$ belongs to `levyDragon`. -/
theorem three_halves_sub_half_I_mem_levyDragon :
    (3 / 2 - Complex.I / 2 : ℂ) ∈ levyDragon := by
  have hval : levyF1 (1 - Complex.I) = 3 / 2 - Complex.I / 2 := by
    rw [levyF1_apply]
    calc
      ((1 + Complex.I) / 2) * (1 - Complex.I) + (1 - Complex.I) / 2
          = (1 - Complex.I ^ 2) / 2 + (1 - Complex.I) / 2 := by ring
      _ = 3 / 2 - Complex.I / 2 := by rw [Complex.I_sq]; ring
  exact hval ▸ levyF1_mem_levyDragon one_sub_I_mem_levyDragon

/-- The extreme point $3/2$ belongs to `levyDragon`. -/
theorem three_halves_mem_levyDragon : (3 / 2 : ℂ) ∈ levyDragon := by
  have hval : levyF1 (3 / 2 - Complex.I / 2) = 3 / 2 := by
    rw [levyF1_apply]
    calc
      ((1 + Complex.I) / 2) * (3 / 2 - Complex.I / 2) + (1 - Complex.I) / 2
          = (3 + 2 * Complex.I - Complex.I ^ 2) / 4 + (1 - Complex.I) / 2 := by ring
      _ = 3 / 2 := by rw [Complex.I_sq]; ring
  exact hval ▸ levyF1_mem_levyDragon three_halves_sub_half_I_mem_levyDragon

/-- The extreme point $-1/2 - i/2$ belongs to `levyDragon`. -/
theorem neg_half_sub_half_I_mem_levyDragon :
    (-(1 / 2) - Complex.I / 2 : ℂ) ∈ levyDragon := by
  have hval : levyF0 (-Complex.I) = -(1 / 2) - Complex.I / 2 := by
    rw [levyF0_apply]
    calc
      ((1 - Complex.I) / 2) * (-Complex.I)
          = (-Complex.I + Complex.I ^ 2) / 2 := by ring
      _ = -(1 / 2) - Complex.I / 2 := by rw [Complex.I_sq]; ring
  exact hval ▸ levyF0_mem_levyDragon neg_I_mem_levyDragon

/-- The extreme point $-1/2$ belongs to `levyDragon`. -/
theorem neg_half_mem_levyDragon : (-(1 / 2) : ℂ) ∈ levyDragon := by
  have hval : levyF0 (-(1 / 2) - Complex.I / 2) = -(1 / 2) := by
    rw [levyF0_apply]
    calc
      ((1 - Complex.I) / 2) * (-(1 / 2) - Complex.I / 2)
          = (-1 + Complex.I ^ 2) / 4 := by ring
      _ = -(1 / 2) := by rw [Complex.I_sq]; ring
  exact hval ▸ levyF0_mem_levyDragon neg_half_sub_half_I_mem_levyDragon

end BoundingOctagonAndExtremePoints

section UniquenessOfReflectionAxis

open Set

private lemma sq_sub_add_sq_sub_le_of_nonneg {z w : ℂ}
    (hz : z ∈ levyOctagon) (hw : w ∈ levyOctagon)
    (hre : 0 ≤ z.re - w.re) (him : 0 ≤ z.im - w.im) :
    (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 ≤ 17 / 4 ∧
      ((z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 = 17 / 4 →
        z = 3 / 2 ∧ w = -(1 / 2) - Complex.I / 2) := by
  rcases hz with ⟨hz1, hz2, hz3, _, _, _, _, _⟩
  rcases hw with ⟨_, _, _, _, hw5, hw6, hw7, _⟩
  set dx : ℝ := z.re - w.re
  set dy : ℝ := z.im - w.im
  have hdx_le : dx ≤ 2 := by linarith
  have hdy_le : dy ≤ 5 / 4 := by linarith
  have hsum_le : dx + dy ≤ 5 / 2 := by linarith
  have hmain : dx ^ 2 + dy ^ 2 ≤ 17 / 4 ∧ (dx ^ 2 + dy ^ 2 = 17 / 4 → dx = 2 ∧ dy = 1 / 2) := by
    rcases le_total dy (1 / 2) with hdy | hdy
    · have h1 : 0 ≤ (2 - dx) * (2 + dx) := mul_nonneg (by linarith) (by linarith)
      have h2 : 0 ≤ (1 / 2 - dy) * (1 / 2 + dy) := mul_nonneg (by linarith) (by linarith)
      have hid : 17 / 4 - (dx ^ 2 + dy ^ 2) =
          (2 - dx) * (2 + dx) + (1 / 2 - dy) * (1 / 2 + dy) := by ring
      refine ⟨by linarith, fun heq ↦ ?_⟩
      have h0 : (2 - dx) * (2 + dx) + (1 / 2 - dy) * (1 / 2 + dy) = 0 := by linarith
      have h10 : (2 - dx) * (2 + dx) = 0 := by linarith
      have h20 : (1 / 2 - dy) * (1 / 2 + dy) = 0 := by linarith
      have hdx2 : 2 - dx = 0 :=
        (mul_eq_zero.mp h10).resolve_right (by linarith)
      have hdy2 : 1 / 2 - dy = 0 :=
        (mul_eq_zero.mp h20).resolve_right (by linarith)
      exact ⟨by linarith, by linarith⟩
    · have h1 : 0 ≤ (5 / 2 - dy - dx) * (5 / 2 - dy + dx) :=
        mul_nonneg (by linarith) (by linarith)
      have h2 : 0 ≤ 2 * (dy - 1 / 2) * (2 - dy) :=
        mul_nonneg (by linarith) (by linarith)
      have hid : 17 / 4 - (dx ^ 2 + dy ^ 2) =
          (5 / 2 - dy - dx) * (5 / 2 - dy + dx) + 2 * (dy - 1 / 2) * (2 - dy) := by ring
      refine ⟨by linarith, fun heq ↦ ?_⟩
      have h0 :
          (5 / 2 - dy - dx) * (5 / 2 - dy + dx) + 2 * (dy - 1 / 2) * (2 - dy) = 0 := by
        linarith
      have h10 : (5 / 2 - dy - dx) * (5 / 2 - dy + dx) = 0 := by linarith
      have h20 : (2 * (dy - 1 / 2)) * (2 - dy) = 0 := by linarith
      have hdy2 : 2 * (dy - 1 / 2) = 0 :=
        (mul_eq_zero.mp h20).resolve_right (by linarith)
      have hdx2 : 5 / 2 - dy - dx = 0 :=
        (mul_eq_zero.mp h10).resolve_right (by linarith)
      exact ⟨by linarith, by linarith⟩
  refine ⟨hmain.1, fun heq ↦ ?_⟩
  rcases hmain.2 heq with ⟨hdx_eq, hdy_eq⟩
  have hz_re : z.re = 3 / 2 := by linarith
  have hw_re : w.re = -(1 / 2) := by linarith
  have hz_im : z.im = 0 := by linarith
  have hw_im : w.im = -(1 / 2) := by linarith
  constructor
  · apply Complex.ext <;> simp [hz_re, hz_im]
  · apply Complex.ext <;> simp [hw_re, hw_im]

private lemma sq_sub_add_sq_sub_le_of_re_nonneg {z w : ℂ}
    (hz : z ∈ levyOctagon) (hw : w ∈ levyOctagon) (hre : 0 ≤ z.re - w.re) :
    (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 ≤ 17 / 4 ∧
      ((z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 = 17 / 4 →
        (z = 3 / 2 ∧ w = -(1 / 2) - Complex.I / 2) ∨
          (z = 3 / 2 - Complex.I / 2 ∧ w = -(1 / 2))) := by
  rcases le_total 0 (z.im - w.im) with him | him
  · obtain ⟨hle, heq⟩ := sq_sub_add_sq_sub_le_of_nonneg hz hw hre him
    exact ⟨hle, fun h ↦ Or.inl (heq h)⟩
  · have hre' : 0 ≤ (levyRefl w).re - (levyRefl z).re := by
      rw [levyRefl_re, levyRefl_re]
      linarith
    have him' : 0 ≤ (levyRefl w).im - (levyRefl z).im := by
      rw [levyRefl_im, levyRefl_im]
      linarith
    have hsq_eq :
        ((levyRefl w).re - (levyRefl z).re) ^ 2 + ((levyRefl w).im - (levyRefl z).im) ^ 2 =
          (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 := by
      rw [levyRefl_re, levyRefl_re, levyRefl_im, levyRefl_im]
      ring
    obtain ⟨hle, heq⟩ := sq_sub_add_sq_sub_le_of_nonneg
      (mapsTo_levyRefl_levyOctagon hw) (mapsTo_levyRefl_levyOctagon hz) hre' him'
    rw [hsq_eq] at hle heq
    refine ⟨hle, fun h ↦ Or.inr ?_⟩
    rcases heq h with ⟨hw', hz'⟩
    have hz_eq : z = levyRefl (-(1 / 2) - Complex.I / 2) := by
      rw [← hz', levyRefl_levyRefl]
    have hw_eq : w = levyRefl (3 / 2) := by
      rw [← hw', levyRefl_levyRefl]
    rw [hz_eq, hw_eq]
    constructor
    · apply Complex.ext
      · simp
        norm_num
      · simp
        norm_num
    · apply Complex.ext
      · simp
        norm_num
      · simp

/-- Sharp squared-distance bound on `levyOctagon`: for all $z, w \in \mathrm{levyOctagon}$,
$(\mathrm{Re}(z) - \mathrm{Re}(w))^2 + (\mathrm{Im}(z) - \mathrm{Im}(w))^2 \le 17/4$. -/
theorem sq_sub_add_sq_sub_le_levyOctagon {z w : ℂ}
    (hz : z ∈ levyOctagon) (hw : w ∈ levyOctagon) :
    (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 ≤ 17 / 4 := by
  rcases le_total 0 (z.re - w.re) with hre | hre
  · exact (sq_sub_add_sq_sub_le_of_re_nonneg hz hw hre).1
  · have hswap : (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 =
        (w.re - z.re) ^ 2 + (w.im - z.im) ^ 2 := by ring
    rw [hswap]
    exact (sq_sub_add_sq_sub_le_of_re_nonneg hw hz (by linarith)).1

/-- Equality characterization for the squared-diameter bound $17/4$ on `levyOctagon` as an explicit
four-case disjunction of ordered pairs. -/
theorem sq_sub_add_sq_sub_eq_iff_levyOctagon {z w : ℂ}
    (hz : z ∈ levyOctagon) (hw : w ∈ levyOctagon) :
    (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 = 17 / 4 ↔
      (z = -(1 / 2) ∧ w = 3 / 2 - Complex.I / 2) ∨
        (z = 3 / 2 - Complex.I / 2 ∧ w = -(1 / 2)) ∨
        (z = 3 / 2 ∧ w = -(1 / 2) - Complex.I / 2) ∨
        (z = -(1 / 2) - Complex.I / 2 ∧ w = 3 / 2) := by
  constructor
  · intro heq
    rcases le_total 0 (z.re - w.re) with hre | hre
    · rcases (sq_sub_add_sq_sub_le_of_re_nonneg hz hw hre).2 heq with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl h)
    · have hswap : (w.re - z.re) ^ 2 + (w.im - z.im) ^ 2 = 17 / 4 := by linarith
      rcases (sq_sub_add_sq_sub_le_of_re_nonneg hw hz (by linarith)).2 hswap with
        ⟨hw', hz'⟩ | ⟨hw', hz'⟩
      · exact Or.inr (Or.inr (Or.inr ⟨hz', hw'⟩))
      · exact Or.inl ⟨hz', hw'⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      · simp
        norm_num

private lemma pair_eq_pair_iff {α : Type*} {a b c d : α} (hcd : c ≠ d) :
    ({a, b} : Set α) = {c, d} ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro h
    have ha : a = c ∨ a = d := by
      have : a ∈ ({c, d} : Set α) := h ▸ mem_insert a {b}
      simpa using this
    rcases ha with hac | had
    · subst hac
      have hd : d = a ∨ d = b := by
        have : d ∈ ({a, b} : Set α) := h.symm ▸ mem_insert_of_mem a (mem_singleton d)
        simpa using this
      exact Or.inl ⟨rfl, (hd.resolve_left hcd.symm).symm⟩
    · subst had
      have hc : c = a ∨ c = b := by
        have : c ∈ ({a, b} : Set α) := h.symm ▸ mem_insert c {a}
        simpa using this
      exact Or.inr ⟨rfl, (hc.resolve_left hcd).symm⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact pair_comm a b

/-- Equality characterization for the squared-diameter bound $17/4$ on `levyOctagon` in terms of
unordered pairs $\{z, w\}$. -/
theorem sq_sub_add_sq_sub_eq_pair_iff_levyOctagon {z w : ℂ}
    (hz : z ∈ levyOctagon) (hw : w ∈ levyOctagon) :
    (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 = 17 / 4 ↔
      ({z, w} : Set ℂ) = {-(1 / 2), 3 / 2 - Complex.I / 2} ∨
        ({z, w} : Set ℂ) = {3 / 2, -(1 / 2) - Complex.I / 2} := by
  have hne1 : (-(1 / 2) : ℂ) ≠ 3 / 2 - Complex.I / 2 := by
    intro h
    have hre := congr_arg Complex.re h
    simp at hre
    norm_num at hre
  have hne2 : (3 / 2 : ℂ) ≠ -(1 / 2) - Complex.I / 2 := by
    intro h
    have hre := congr_arg Complex.re h
    simp at hre
    norm_num at hre
  rw [sq_sub_add_sq_sub_eq_iff_levyOctagon hz hw, pair_eq_pair_iff hne1, pair_eq_pair_iff hne2]
  tauto

/-- Every planar line reflection preserving `levyDragon` equals `levyRefl`. -/
theorem eq_levyRefl_of_isLineReflection_levyDragon {σ : ℂ → ℂ} {L : Set ℂ}
    (hσ : IsLineReflection σ L) (hF : σ '' levyDragon = levyDragon) :
    σ = levyRefl := by
  rcases hσ.1 with ⟨u, c, _, hσ_eq, _⟩
  have hmem_oct : ∀ {z : ℂ}, z ∈ levyDragon → σ z ∈ levyOctagon := fun hz ↦
    levyDragon_subset_levyOctagon (hF ▸ mem_image_of_mem σ hz)
  have hsq : ∀ z w : ℂ,
      ((σ z).re - (σ w).re) ^ 2 + ((σ z).im - (σ w).im) ^ 2 =
        (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 := fun z w ↦ by
    rw [← dist_sq_eq_re_im, ← dist_sq_eq_re_im, hσ.dist_eq]
  let p₁ : ℂ := -(1 / 2)
  let q₁ : ℂ := 3 / 2 - Complex.I / 2
  let p₂ : ℂ := 3 / 2
  let q₂ : ℂ := -(1 / 2) - Complex.I / 2
  have hp₁ : σ p₁ ∈ levyOctagon := hmem_oct neg_half_mem_levyDragon
  have hq₁ : σ q₁ ∈ levyOctagon := hmem_oct three_halves_sub_half_I_mem_levyDragon
  have hp₂ : σ p₂ ∈ levyOctagon := hmem_oct three_halves_mem_levyDragon
  have hq₂ : σ q₂ ∈ levyOctagon := hmem_oct neg_half_sub_half_I_mem_levyDragon
  have hd₁ : ((σ p₁).re - (σ q₁).re) ^ 2 + ((σ p₁).im - (σ q₁).im) ^ 2 = 17 / 4 := by
    rw [hsq]
    dsimp only [p₁, q₁]
    simp
    norm_num
  have hd₂ : ((σ p₂).re - (σ q₂).re) ^ 2 + ((σ p₂).im - (σ q₂).im) ^ 2 = 17 / 4 := by
    rw [hsq]
    dsimp only [p₂, q₂]
    simp
    norm_num
  have hstar₁ : star q₁ - star p₁ = 2 + Complex.I / 2 := by
    dsimp only [p₁, q₁]
    apply Complex.ext
    · simp
      norm_num
    · simp
      norm_num
  have hstar₂ : star p₂ - star q₂ = 2 - Complex.I / 2 := by
    dsimp only [p₂, q₂]
    apply Complex.ext
    · simp
      norm_num
    · simp
      norm_num
  have hdiff₁ : σ q₁ - σ p₁ = u * (2 + Complex.I / 2) := by
    rw [hσ_eq q₁, hσ_eq p₁, ← hstar₁]
    ring
  have hdiff₂ : σ p₂ - σ q₂ = u * (2 - Complex.I / 2) := by
    rw [hσ_eq p₂, hσ_eq q₂, ← hstar₂]
    ring
  have hcross :
      (2 + Complex.I / 2) * (σ p₂ - σ q₂) = (σ q₁ - σ p₁) * (2 - Complex.I / 2) := by
    rw [hdiff₁, hdiff₂]
    ring
  have h2I_ne : (2 + Complex.I / 2 : ℂ) ≠ 0 := by
    intro h0
    have hre := congr_arg Complex.re h0
    simp at hre
  have hcases₁ := (sq_sub_add_sq_sub_eq_iff_levyOctagon hp₁ hq₁).mp hd₁
  have hcases₂ := (sq_sub_add_sq_sub_eq_iff_levyOctagon hp₂ hq₂).mp hd₂
  rcases hcases₁ with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩
  · exfalso
    rw [h1a, h1b] at hcross
    rcases hcases₂ with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ <;>
      rw [h2a, h2b] at hcross
    · have him := congr_arg Complex.im hcross
      simp at him
      norm_num at him
    · have him := congr_arg Complex.im hcross
      simp at him
      norm_num at him
    · have him := congr_arg Complex.im hcross
      simp at him
      norm_num at him
    · have hre := congr_arg Complex.re hcross
      simp at hre
      norm_num at hre
  · exfalso
    rw [h1a, h1b] at hcross
    rcases hcases₂ with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ <;>
      rw [h2a, h2b] at hcross
    · have him := congr_arg Complex.im hcross
      simp at him
      norm_num at him
    · have him := congr_arg Complex.im hcross
      simp at him
      norm_num at him
    · have hre := congr_arg Complex.re hcross
      simp at hre
      norm_num at hre
    · have him := congr_arg Complex.im hcross
      simp at him
      norm_num at him
  · have hu_eq : u = -1 := by
      have hmul : (u + 1) * (2 + Complex.I / 2) = 0 := by
        have hq2p2 : (-(1 / 2) - Complex.I / 2 - 3 / 2 : ℂ) = -(2 + Complex.I / 2) := by
          ring
        rw [h1a, h1b, hq2p2] at hdiff₁
        linear_combination hdiff₁.symm
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hmul).resolve_right h2I_ne)
    have hc_eq : c = 1 := by
      have hp1_val := hσ_eq p₁
      rw [h1a, hu_eq] at hp1_val
      have hsp1 : star p₁ = -(1 / 2 : ℂ) := by
        dsimp only [p₁]
        simp
      rw [hsp1] at hp1_val
      linear_combination -hp1_val
    funext z
    rw [hσ_eq z, hu_eq, hc_eq, levyRefl_apply]
    ring
  · exfalso
    have hu_eq : u = 1 := by
      have hmul : (u - 1) * (2 + Complex.I / 2) = 0 := by
        have hp2q2 : (3 / 2 - (-(1 / 2) - Complex.I / 2) : ℂ) = 2 + Complex.I / 2 := by
          ring
        rw [h1a, h1b, hp2q2] at hdiff₁
        linear_combination hdiff₁.symm
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right h2I_ne)
    have hc_eq : c = -Complex.I / 2 := by
      have hp1_val := hσ_eq p₁
      rw [h1a, hu_eq, one_mul] at hp1_val
      have hsp1 : star p₁ = -(1 / 2 : ℂ) := by
        dsimp only [p₁]
        simp
      rw [hsp1] at hp1_val
      linear_combination -hp1_val
    have hnegI_oct : σ (-Complex.I) ∈ levyOctagon := hmem_oct neg_I_mem_levyDragon
    have hnegI_val : σ (-Complex.I) = Complex.I / 2 := by
      rw [hσ_eq (-Complex.I), hu_eq, hc_eq]
      apply Complex.ext
      · simp
      · simp
        norm_num
    rw [hnegI_val, mem_levyOctagon_iff] at hnegI_oct
    have him := hnegI_oct.2.2.1
    simp at him
    norm_num at him

/-- Pointwise form of `eq_levyRefl_of_isLineReflection_levyDragon`: any planar line reflection
preserving `levyDragon` satisfies $\sigma(z) = 1 - \overline{z}$ for all $z \in \mathbb{C}$. -/
theorem apply_eq_levyRefl_of_isLineReflection_levyDragon {σ : ℂ → ℂ} {L : Set ℂ}
    (hσ : IsLineReflection σ L) (hF : σ '' levyDragon = levyDragon) (z : ℂ) :
    σ z = levyRefl z :=
  congr_fun (eq_levyRefl_of_isLineReflection_levyDragon hσ hF) z

/-- A subset $L \subseteq \mathbb{C}$ is a reflection symmetry axis of `levyDragon` if and only if
$L = \mathrm{bisectorLine}\,0\,1$. -/
theorem isReflectionAxis_levyDragon_iff (L : Set ℂ) :
    IsReflectionAxis L levyDragon ↔ L = bisectorLine 0 1 := by
  constructor
  · rintro ⟨σ, hσ, hF⟩
    have hEq := eq_levyRefl_of_isLineReflection_levyDragon hσ hF
    rw [hσ.2, hEq, ← isLineReflection_levyRefl.2]
  · rintro rfl
    exact isReflectionAxis_bisectorLine_levyDragon

/-- Non-singular complex-linear maps $z \mapsto \lambda z + \tau$ ($\lambda \neq 0$) map
perpendicular bisectors to perpendicular bisectors:
$S(\mathrm{bisectorLine}\,a\,b) = \mathrm{bisectorLine}(S(a), S(b))$. -/
theorem image_mul_add_bisectorLine {lam : ℂ} (hlam : lam ≠ 0) (tau a b : ℂ) :
    (fun z : ℂ ↦ lam * z + tau) '' bisectorLine a b =
      bisectorLine (lam * a + tau) (lam * b + tau) := by
  have hnorm : 0 < ‖lam‖ := norm_pos_iff.mpr hlam
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_bisectorLine_iff] at hz ⊢
    have h1 : dist (lam * z + tau) (lam * a + tau) = ‖lam‖ * dist z a := by
      rw [Complex.dist_eq, Complex.dist_eq]
      have : (lam * z + tau) - (lam * a + tau) = lam * (z - a) := by ring
      rw [this, norm_mul]
    have h2 : dist (lam * z + tau) (lam * b + tau) = ‖lam‖ * dist z b := by
      rw [Complex.dist_eq, Complex.dist_eq]
      have : (lam * z + tau) - (lam * b + tau) = lam * (z - b) := by ring
      rw [this, norm_mul]
    rw [h1, h2, hz]
  · intro hw
    refine ⟨lam⁻¹ * (w - tau), ?_, ?_⟩
    · rw [mem_bisectorLine_iff] at hw ⊢
      have h1 : dist w (lam * a + tau) = ‖lam‖ * dist (lam⁻¹ * (w - tau)) a := by
        rw [Complex.dist_eq, Complex.dist_eq]
        have : w - (lam * a + tau) = lam * (lam⁻¹ * (w - tau) - a) := by
          field_simp [hlam]
          ring
        rw [this, norm_mul]
      have h2 : dist w (lam * b + tau) = ‖lam‖ * dist (lam⁻¹ * (w - tau)) b := by
        rw [Complex.dist_eq, Complex.dist_eq]
        have : w - (lam * b + tau) = lam * (lam⁻¹ * (w - tau) - b) := by
          field_simp [hlam]
          ring
        rw [this, norm_mul]
      rw [h1, h2] at hw
      exact mul_left_cancel₀ hnorm.ne' hw
    · field_simp [hlam]
      ring

private lemma isLineReflection_conj_mul_add {lam : ℂ} (hlam : lam ≠ 0) (tau : ℂ)
    {σ : ℂ → ℂ} {L : Set ℂ} (hσ : IsLineReflection σ L) :
    IsLineReflection (fun w ↦ lam * σ (lam⁻¹ * (w - tau)) + tau)
      ((fun z ↦ lam * z + tau) '' L) := by
  rcases hσ.1 with ⟨u, c, hu, hσ_eq, hinv⟩
  refine ⟨⟨(lam / star lam) * u,
    -(lam / star lam) * u * star tau + lam * c + tau, ?_, ?_, ?_⟩, ?_⟩
  · rw [norm_mul, norm_div, norm_star, div_self (norm_ne_zero_iff.mpr hlam), one_mul, hu]
  · intro w
    dsimp only
    rw [hσ_eq (lam⁻¹ * (w - tau)), star_mul, star_inv₀, star_sub]
    field_simp [hlam, star_ne_zero.mpr hlam]
    ring
  · intro w
    dsimp only
    have hcancel : lam⁻¹ * ((lam * σ (lam⁻¹ * (w - tau)) + tau) - tau) =
        σ (lam⁻¹ * (w - tau)) := by
      field_simp [hlam]
      ring
    rw [hcancel, hinv]
    field_simp [hlam]
    ring
  · ext w
    simp only [mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hcancel : lam⁻¹ * ((lam * z + tau) - tau) = z := by
        field_simp [hlam]
        ring
      rw [hcancel, hσ.mem_iff.mp hz]
    · intro hw
      refine ⟨lam⁻¹ * (w - tau), hσ.mem_iff.mpr ?_, by field_simp [hlam]; ring⟩
      have hmul : lam * σ (lam⁻¹ * (w - tau)) = lam * (lam⁻¹ * (w - tau)) := by
        calc
          lam * σ (lam⁻¹ * (w - tau)) = w - tau := eq_sub_of_add_eq hw
          _ = lam * (lam⁻¹ * (w - tau)) := by field_simp [hlam]
      exact mul_left_cancel₀ hlam hmul

/-- Equivariance of `IsReflectionAxis` under non-singular complex-linear maps
$z \mapsto \lambda z + \tau$ ($\lambda \neq 0$). -/
theorem isReflectionAxis_image_mul_add_iff {lam : ℂ} (hlam : lam ≠ 0) (tau : ℂ)
    (L F : Set ℂ) :
    IsReflectionAxis ((fun z : ℂ ↦ lam * z + tau) '' L)
        ((fun z : ℂ ↦ lam * z + tau) '' F) ↔
      IsReflectionAxis L F := by
  let S : ℂ → ℂ := fun z ↦ lam * z + tau
  let Sinv : ℂ → ℂ := fun w ↦ lam⁻¹ * (w - tau)
  have hSSinv : ∀ w, S (Sinv w) = w := fun w ↦ by
    dsimp only [S, Sinv]
    field_simp [hlam]
    ring
  have hSinvS : ∀ z, Sinv (S z) = z := fun z ↦ by
    dsimp only [S, Sinv]
    field_simp [hlam]
    ring
  constructor
  · rintro ⟨σ', hσ', hF'⟩
    have hL_inv : Sinv '' (S '' L) = L := by
      simp only [image_image, hSinvS, image_id']
    have hF_inv : Sinv '' (S '' F) = F := by
      simp only [image_image, hSinvS, image_id']
    have hinv_ne : lam⁻¹ ≠ 0 := inv_ne_zero hlam
    have hconj := isLineReflection_conj_mul_add hinv_ne (-lam⁻¹ * tau) hσ'
    have hfun : (fun z : ℂ ↦ lam⁻¹ * z + -lam⁻¹ * tau) = Sinv := by
      funext z
      dsimp only [Sinv]
      ring
    rw [hfun, hL_inv] at hconj
    have hσ_fn :
        (fun z : ℂ ↦ Sinv (σ' (S z))) =
          (fun w : ℂ ↦ lam⁻¹ * σ' ((lam⁻¹)⁻¹ * (w - -lam⁻¹ * tau)) + -lam⁻¹ * tau) := by
      funext z
      dsimp only [S, Sinv]
      have harg : (lam⁻¹)⁻¹ * (z - -lam⁻¹ * tau) = lam * z + tau := by
        field_simp [hlam]
        ring
      rw [harg]
      ring
    refine ⟨fun z ↦ Sinv (σ' (S z)), hσ_fn ▸ hconj, ?_⟩
    calc
      (fun z ↦ Sinv (σ' (S z))) '' F
          = Sinv '' (σ' '' (S '' F)) := by simp only [image_image]
      _ = Sinv '' (S '' F) := by rw [hF']
      _ = F := hF_inv
  · rintro ⟨σ, hσ, hF⟩
    refine ⟨fun w ↦ S (σ (Sinv w)), isLineReflection_conj_mul_add hlam tau hσ, ?_⟩
    calc
      (fun w ↦ S (σ (Sinv w))) '' (S '' F)
          = S '' (σ '' F) := by simp only [image_image, hSinvS]
      _ = S '' F := by rw [hF]

/-- Unique reflection symmetry axis of a non-singular linear transform
$S(\Lambda) = \{\lambda z + \tau \mid z \in \Lambda\}$ ($\lambda \neq 0$): $L \subseteq \mathbb{C}$
is a reflection symmetry axis of $S(\Lambda)$ if and only if $L$ is the perpendicular bisector of
$\tau$ and $\lambda + \tau$. -/
theorem isReflectionAxis_image_mul_add_levyDragon_iff {lam : ℂ} (hlam : lam ≠ 0) (tau : ℂ)
    (L : Set ℂ) :
    IsReflectionAxis L ((fun z : ℂ ↦ lam * z + tau) '' levyDragon) ↔
      L = bisectorLine tau (lam + tau) := by
  let S : ℂ → ℂ := fun z ↦ lam * z + tau
  let Sinv : ℂ → ℂ := fun w ↦ lam⁻¹ * (w - tau)
  have hSSinv : ∀ w, S (Sinv w) = w := fun w ↦ by
    dsimp only [S, Sinv]
    field_simp [hlam]
    ring
  have hSinvS : ∀ z, Sinv (S z) = z := fun z ↦ by
    dsimp only [S, Sinv]
    field_simp [hlam]
    ring
  have hL_eq : S '' (Sinv '' L) = L := by
    simp only [image_image, hSSinv, image_id']
  conv_lhs => rw [← hL_eq]
  rw [isReflectionAxis_image_mul_add_iff hlam tau (Sinv '' L) levyDragon,
    isReflectionAxis_levyDragon_iff]
  constructor
  · intro h
    rw [← hL_eq, h, image_mul_add_bisectorLine hlam tau 0 1, mul_zero, zero_add, mul_one]
  · rintro rfl
    have hbis : bisectorLine tau (lam + tau) = S '' bisectorLine 0 1 := by
      rw [image_mul_add_bisectorLine hlam tau 0 1, mul_zero, zero_add, mul_one]
    rw [hbis]
    simp only [image_image, hSinvS, image_id']

end UniquenessOfReflectionAxis

end Papers.arxiv_2606_05565
