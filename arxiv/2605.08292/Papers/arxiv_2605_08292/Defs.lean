module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Molodtsov, Alexander Miasnikov,
   Aleksandr Beznosikov, "Hierarchical Mixture-of-Experts with Two-Stage Optimization",
   arXiv:2605.08292 (v1), https://arxiv.org/abs/2605.08292v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Barycenter
public import Mathlib.Order.Partition.Finpartition
import Mathlib.Algebra.Order.Chebyshev

/-!
# Standard Simplex Concentration, Softmax Routing, and Group-Local Top-`K`

Foundational carriers and operators for grouped sparse Mixture-of-Experts (`Hi-MoE`):
simplex concentration inequalities on `Convexity.StdSimplex`, softmax and temperature-scaled
bias-corrected routers, indexed expert group partitions with `Finpartition` bridge, and
deterministic group-local Top-`K` selection.

## Main declarations

* `Papers.arxiv_2605_08292.mkStdSimplex`,
  `Papers.arxiv_2605_08292.inv_card_le_norm_sq_of_stdSimplex`,
  `Papers.arxiv_2605_08292.norm_sq_eq_inv_card_iff`: finite-coordinate constructor for
  `Convexity.StdSimplex` and characterization of the uniform barycenter as the unique minimizer of
  squared Euclidean `ℓ₂` norm on the probability simplex.
* `Papers.arxiv_2605_08292.softmax`, `Papers.arxiv_2605_08292.emaLogits`,
  `Papers.arxiv_2605_08292.biasCorrectedRouter`: softmax simplex map, exponential moving average
  logit update, and bias-corrected router.
* `Papers.arxiv_2605_08292.ExpertGroupPartition`: indexed partition of `Fin N` into `M`
  pairwise-disjoint nonempty expert groups with bridge `toFinpartition` and maximum group size
  `maxGroupSize`.
* `Papers.arxiv_2605_08292.IsGroupTopKSet`, `Papers.arxiv_2605_08292.groupTopKSet`,
  `Papers.arxiv_2605_08292.topKSet`: invariant specification and canonical deterministic
  realization of group-local and global Top-`K` expert selection.

## Source correspondence

* `arXiv:2605.08292v1` (`main_arxiv.tex` Sections 2--3): softmax routing (`main_arxiv.tex:150-152`,
  `main_arxiv.tex:263`), uniform group concentration minimum (`main_arxiv.tex:316-318`),
  bias-corrected routing with EMA logits (`main_arxiv.tex:375-384`), and Top-`K` / group-local
  Top-`K_m` operators (`main_arxiv.tex:155-165`, `main_arxiv.tex:260-273`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_08292

open scoped BigOperators RealInnerProductSpace

/-! ### Standard simplex and Euclidean squared `ℓ₂` norm helpers -/

/-- Construct an element of `Convexity.StdSimplex ℝ ι` on a finite index type from nonnegative
weights summing to `1`. -/
noncomputable def mkStdSimplex {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (hnonneg : ∀ i : ι, 0 ≤ f i) (hsum : ∑ i : ι, f i = 1) : Convexity.StdSimplex ℝ ι where
  weights := Finsupp.equivFunOnFinite.symm f
  nonneg := fun i ↦ by simpa using hnonneg i
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    simpa using hsum

@[simp]
theorem weights_mkStdSimplex_apply {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (hnonneg : ∀ i : ι, 0 ≤ f i) (hsum : ∑ i : ι, f i = 1) (i : ι) :
    (mkStdSimplex f hnonneg hsum).weights i = f i := by
  simp [mkStdSimplex]

@[simp]
theorem coe_weights_mkStdSimplex {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (hnonneg : ∀ i : ι, 0 ≤ f i) (hsum : ∑ i : ι, f i = 1) :
    (⇑(mkStdSimplex f hnonneg hsum).weights : ι → ℝ) = f := by
  ext i
  exact weights_mkStdSimplex_apply f hnonneg hsum i

private theorem stdSimplex_ext {ι : Type*} {p q : Convexity.StdSimplex ℝ ι}
    (h : ∀ i : ι, p.weights i = q.weights i) : p = q :=
  Convexity.StdSimplex.weights_inj.mp (Finsupp.ext h)

private theorem norm_toLp_sq {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ ι)‖ ^ 2 = ∑ i : ι, v i ^ 2 := by
  simpa using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 v)

/-- Uniform simplex barycenter has squared Euclidean `ℓ₂` norm `(Fintype.card ι)⁻¹`. -/
theorem norm_toLp_barycenter_sq {ι : Type*} [Fintype ι] [Nonempty ι] :
    ‖(WithLp.toLp 2
        (⇑(Convexity.StdSimplex.barycenter (K := ℝ) (M := ι)).weights) :
          EuclideanSpace ℝ ι)‖ ^ 2 =
      (Fintype.card ι : ℝ)⁻¹ := by
  rw [norm_toLp_sq]
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  calc
    ∑ i : ι, ((Convexity.StdSimplex.barycenter (K := ℝ) (M := ι)).weights i) ^ 2
        = ∑ _i : ι, ((Fintype.card ι : ℝ)⁻¹) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Convexity.StdSimplex.weights_barycenter_apply]
    _ = (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ)⁻¹) ^ 2 := by simp
    _ = (Fintype.card ι : ℝ)⁻¹ := by
          have hne : (Fintype.card ι : ℝ) ≠ 0 := hcard.ne'
          field_simp [hne]

/-- On `Convexity.StdSimplex ℝ ι`, the squared Euclidean `ℓ₂` norm is bounded below by
`(Fintype.card ι)⁻¹`. -/
theorem inv_card_le_norm_sq_of_stdSimplex {ι : Type*} [Fintype ι]
    (p : Convexity.StdSimplex ℝ ι) :
    (Fintype.card ι : ℝ)⁻¹ ≤
      ‖(WithLp.toLp 2 (⇑p.weights) : EuclideanSpace ℝ ι)‖ ^ 2 := by
  have : Nonempty ι := p.nonempty
  rw [norm_toLp_sq]
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hcs : (∑ i : ι, p.weights i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i : ι, p.weights i ^ 2 := by
    simpa using (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι)) (f := ⇑p.weights))
  rw [p.total_of_fintype, one_pow] at hcs
  exact (inv_le_iff_one_le_mul₀' hcard).mpr hcs

/-- On `Convexity.StdSimplex ℝ ι`, the squared Euclidean `ℓ₂` norm equals `(Fintype.card ι)⁻¹`
if and only if every coordinate equals `(Fintype.card ι)⁻¹`. -/
theorem norm_sq_eq_inv_card_iff {ι : Type*} [Fintype ι]
    (p : Convexity.StdSimplex ℝ ι) :
    ‖(WithLp.toLp 2 (⇑p.weights) : EuclideanSpace ℝ ι)‖ ^ 2 = (Fintype.card ι : ℝ)⁻¹ ↔
      ∀ i : ι, p.weights i = (Fintype.card ι : ℝ)⁻¹ := by
  have : Nonempty ι := p.nonempty
  rw [norm_toLp_sq]
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hne : (Fintype.card ι : ℝ) ≠ 0 := hcard.ne'
  have hident :
      ∑ i : ι, (p.weights i - (Fintype.card ι : ℝ)⁻¹) ^ 2 =
        (∑ i : ι, p.weights i ^ 2) - (Fintype.card ι : ℝ)⁻¹ := by
    have hexp :
        ∀ i : ι, (p.weights i - (Fintype.card ι : ℝ)⁻¹) ^ 2 =
          p.weights i ^ 2 - 2 * (Fintype.card ι : ℝ)⁻¹ * p.weights i +
            ((Fintype.card ι : ℝ)⁻¹) ^ 2 := by
      intro i
      ring
    simp_rw [hexp]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, p.total_of_fintype]
    simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hne]
    ring
  constructor
  · intro heq i
    have hzero : ∑ j : ι, (p.weights j - (Fintype.card ι : ℝ)⁻¹) ^ 2 = 0 := by
      rw [hident, heq, sub_self]
    have hterm : (p.weights i - (Fintype.card ι : ℝ)⁻¹) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hzero i (Finset.mem_univ i)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hterm)
  · intro hunif
    have hzero : ∑ j : ι, (p.weights j - (Fintype.card ι : ℝ)⁻¹) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hunif j, sub_self, zero_pow two_ne_zero]
    linarith

/-- On `Convexity.StdSimplex ℝ ι`, the squared Euclidean `ℓ₂` norm is at most `1`. -/
theorem norm_sq_le_one_of_stdSimplex {ι : Type*} [Fintype ι]
    (p : Convexity.StdSimplex ℝ ι) :
    ‖(WithLp.toLp 2 (⇑p.weights) : EuclideanSpace ℝ ι)‖ ^ 2 ≤ 1 := by
  rw [norm_toLp_sq]
  calc
    ∑ i : ι, p.weights i ^ 2 ≤ ∑ i : ι, p.weights i * 1 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have h0 : 0 ≤ p.weights i := p.weights_nonneg i
      have h1 : p.weights i ≤ 1 := p.weights_apply_le_one i
      nlinarith
    _ = 1 := by simp [p.total_of_fintype]

/-! ### Softmax and bias-corrected routing -/

/-- Coordinatewise softmax vector `exp(z_i) / ∑_j exp(z_j)` on `Fin N → ℝ`. -/
noncomputable def softmaxVec {N : ℕ} (z : Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦ Real.exp (z i) / ∑ j : Fin N, Real.exp (z j)

theorem softmaxVec_def {N : ℕ} (z : Fin N → ℝ) :
    softmaxVec z = fun i ↦ Real.exp (z i) / ∑ j : Fin N, Real.exp (z j) := by
  rfl

@[simp]
theorem softmaxVec_apply {N : ℕ} (z : Fin N → ℝ) (i : Fin N) :
    softmaxVec z i = Real.exp (z i) / ∑ j : Fin N, Real.exp (z j) := by
  rfl

/-- Every coordinate of `softmaxVec z` is strictly positive when `N ≥ 1`. -/
theorem softmaxVec_pos {N : ℕ} [NeZero N] (z : Fin N → ℝ) (i : Fin N) :
    0 < softmaxVec z i := by
  rw [softmaxVec_apply]
  refine div_pos (Real.exp_pos _) ?_
  exact Finset.sum_pos (fun j _ ↦ Real.exp_pos (z j)) Finset.univ_nonempty

/-- For `N ≥ 1`, the coordinates of `softmaxVec z` sum to `1`. -/
theorem sum_softmaxVec {N : ℕ} [NeZero N] (z : Fin N → ℝ) :
    ∑ i : Fin N, softmaxVec z i = 1 := by
  have hden : 0 < ∑ j : Fin N, Real.exp (z j) :=
    Finset.sum_pos (fun j _ ↦ Real.exp_pos (z j)) Finset.univ_nonempty
  simp_rw [softmaxVec_apply, div_eq_mul_inv]
  rw [← Finset.sum_mul, mul_inv_cancel₀ hden.ne']

/-- Canonical softmax map from logits `Fin N → ℝ` into `Convexity.StdSimplex ℝ (Fin N)`. -/
noncomputable def softmax {N : ℕ} [NeZero N] (z : Fin N → ℝ) :
    Convexity.StdSimplex ℝ (Fin N) :=
  mkStdSimplex (softmaxVec z) (fun i ↦ (softmaxVec_pos z i).le) (sum_softmaxVec z)

theorem softmax_def {N : ℕ} [NeZero N] (z : Fin N → ℝ) :
    softmax z =
      mkStdSimplex (softmaxVec z) (fun i ↦ (softmaxVec_pos z i).le) (sum_softmaxVec z) := by
  rfl

@[simp]
theorem weights_softmax_apply {N : ℕ} [NeZero N] (z : Fin N → ℝ) (i : Fin N) :
    (softmax z).weights i = Real.exp (z i) / ∑ j : Fin N, Real.exp (z j) := by
  simp [softmax]

/-- Every strictly positive probability vector in `Convexity.StdSimplex ℝ (Fin N)` is realized as
`softmax (fun i ↦ Real.log (p.weights i))`. -/
theorem softmax_log_eq {N : ℕ} [NeZero N] (p : Convexity.StdSimplex ℝ (Fin N))
    (hp : ∀ i : Fin N, 0 < p.weights i) :
    softmax (fun i ↦ Real.log (p.weights i)) = p := by
  refine stdSimplex_ext fun i ↦ ?_
  rw [weights_softmax_apply, Real.exp_log (hp i)]
  have hsum : ∑ j : Fin N, Real.exp (Real.log (p.weights j)) = 1 := by
    calc
      ∑ j : Fin N, Real.exp (Real.log (p.weights j)) = ∑ j : Fin N, p.weights j :=
        Finset.sum_congr rfl fun j _ ↦ Real.exp_log (hp j)
      _ = 1 := p.total_of_fintype
  rw [hsum, div_one]

/-- Exponential moving average update `ḡ⁺ = β ḡ + (1 - β) g(x)` for router logits. -/
def emaLogits {N : ℕ} (β : ℝ) (gBar gCur : Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦ β * gBar i + (1 - β) * gCur i

theorem emaLogits_def {N : ℕ} (β : ℝ) (gBar gCur : Fin N → ℝ) :
    emaLogits β gBar gCur = fun i ↦ β * gBar i + (1 - β) * gCur i := by
  rfl

@[simp]
theorem emaLogits_apply {N : ℕ} (β : ℝ) (gBar gCur : Fin N → ℝ) (i : Fin N) :
    emaLogits β gBar gCur i = β * gBar i + (1 - β) * gCur i := by
  rfl

/-- Temperature-scaled, bias-corrected softmax router `softmax((g(x) - τ ḡ) / T)`. -/
noncomputable def biasCorrectedRouter {X : Type*} {N : ℕ} [NeZero N]
    (g : X → Fin N → ℝ) (gBar : Fin N → ℝ) (τ T : ℝ) (x : X) :
    Convexity.StdSimplex ℝ (Fin N) :=
  softmax fun i ↦ (g x i - τ * gBar i) / T

theorem biasCorrectedRouter_def {X : Type*} {N : ℕ} [NeZero N]
    (g : X → Fin N → ℝ) (gBar : Fin N → ℝ) (τ T : ℝ) (x : X) :
    biasCorrectedRouter g gBar τ T x = softmax fun i ↦ (g x i - τ * gBar i) / T := by
  rfl

@[simp]
theorem weights_biasCorrectedRouter_apply {X : Type*} {N : ℕ} [NeZero N]
    (g : X → Fin N → ℝ) (gBar : Fin N → ℝ) (τ T : ℝ) (x : X) (i : Fin N) :
    (biasCorrectedRouter g gBar τ T x).weights i =
      Real.exp ((g x i - τ * gBar i) / T) /
        ∑ j : Fin N, Real.exp ((g x j - τ * gBar j) / T) := by
  simp [biasCorrectedRouter]

/-! ### Expert group partitions -/

/-- Indexed partition `{𝒢_g}_{g=1}^M` of `N` experts into `M` pairwise-disjoint nonempty groups
covering `Fin N`. -/
@[ext]
structure ExpertGroupPartition (M N : ℕ) where
  /-- Expert index subset `𝒢_g ⊆ Fin N` assigned to group `g`. -/
  groups : Fin M → Finset (Fin N)
  /-- Distinct expert groups are disjoint. -/
  pairwiseDisjoint : (Set.univ : Set (Fin M)).PairwiseDisjoint groups
  /-- Union of all expert groups covers `Fin N`. -/
  biUnion_eq_univ : Finset.univ.biUnion groups = Finset.univ
  /-- Each expert group is nonempty. -/
  groups_nonempty : ∀ g : Fin M, (groups g).Nonempty

/-- Canonical `Finpartition` of `Finset.univ : Finset (Fin N)` induced by an indexed
`ExpertGroupPartition`. -/
def ExpertGroupPartition.toFinpartition {M N : ℕ}
    (P : ExpertGroupPartition M N) : Finpartition (Finset.univ : Finset (Fin N)) where
  parts := Finset.univ.image P.groups
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro s hs t ht hst
    rcases Finset.mem_image.mp hs with ⟨g₁, _, rfl⟩
    rcases Finset.mem_image.mp ht with ⟨g₂, _, rfl⟩
    have hne : g₁ ≠ g₂ := fun h ↦ hst (congrArg P.groups h)
    exact P.pairwiseDisjoint (Set.mem_univ g₁) (Set.mem_univ g₂) hne
  sup_parts := by
    calc
      (Finset.univ.image P.groups).sup id
          = Finset.univ.sup (id ∘ P.groups) := Finset.sup_image Finset.univ P.groups id
      _ = Finset.univ.biUnion P.groups := Finset.sup_eq_biUnion Finset.univ P.groups
      _ = Finset.univ := P.biUnion_eq_univ
  bot_notMem := by
    intro hempty
    rcases Finset.mem_image.mp hempty with ⟨g, _, hg⟩
    exact (P.groups_nonempty g).ne_empty hg

/-- Summing a function over `Fin N` equals summing groupwise over an `ExpertGroupPartition`. -/
theorem ExpertGroupPartition.sum_groups {M N : ℕ} {α : Type*} [AddCommMonoid α]
    (P : ExpertGroupPartition M N) (f : Fin N → α) :
    ∑ g : Fin M, ∑ e ∈ P.groups g, f e = ∑ e : Fin N, f e := by
  have hdisj : ((Finset.univ : Finset (Fin M)) : Set (Fin M)).PairwiseDisjoint P.groups := by
    simpa using P.pairwiseDisjoint
  rw [← Finset.sum_biUnion hdisj, P.biUnion_eq_univ]

/-- Total expert count equals the sum of group cardinalities. -/
theorem ExpertGroupPartition.sum_card_groups {M N : ℕ} (P : ExpertGroupPartition M N) :
    ∑ g : Fin M, (P.groups g).card = N := by
  simpa using P.sum_groups (fun _ ↦ (1 : ℕ))

/-- Maximum expert group size `S_max = max_{g ∈ [M]} |𝒢_g|`. -/
def ExpertGroupPartition.maxGroupSize {M N : ℕ} (P : ExpertGroupPartition M N) : ℕ :=
  Finset.univ.sup fun g : Fin M ↦ (P.groups g).card

theorem ExpertGroupPartition.maxGroupSize_def {M N : ℕ} (P : ExpertGroupPartition M N) :
    P.maxGroupSize = Finset.univ.sup fun g : Fin M ↦ (P.groups g).card := by
  rfl

/-- When `M ≥ 1`, `maxGroupSize` agrees with `Finset.sup'` over the nonempty group index set. -/
theorem ExpertGroupPartition.maxGroupSize_eq_sup' {M N : ℕ} [NeZero M]
    (P : ExpertGroupPartition M N) :
    P.maxGroupSize = Finset.univ.sup' Finset.univ_nonempty fun g : Fin M ↦ (P.groups g).card := by
  rw [maxGroupSize_def, ← Finset.sup'_eq_sup]

/-- Every group has cardinality at most `P.maxGroupSize`. -/
theorem ExpertGroupPartition.card_le_maxGroupSize {M N : ℕ}
    (P : ExpertGroupPartition M N) (g : Fin M) :
    (P.groups g).card ≤ P.maxGroupSize :=
  Finset.le_sup (f := fun h : Fin M ↦ (P.groups h).card) (Finset.mem_univ g)

/-- When `M ≥ 1`, `P.maxGroupSize` is strictly positive because every group is nonempty. -/
theorem ExpertGroupPartition.maxGroupSize_pos {M N : ℕ} [NeZero M]
    (P : ExpertGroupPartition M N) : 0 < P.maxGroupSize := by
  have hg : 0 < (P.groups 0).card := (P.groups_nonempty 0).card_pos
  exact hg.trans_le (P.card_le_maxGroupSize 0)

/-! ### Top-`K` and group-local Top-`K_m` operators -/

/-- Specification that `S ⊆ G` selects `min K |G|` experts in `G` with maximal routing weight:
every selected expert has score at least every unselected expert in `G`. -/
def IsGroupTopKSet {N : ℕ} (p : Fin N → ℝ) (G : Finset (Fin N)) (K : ℕ)
    (S : Finset (Fin N)) : Prop :=
  S ⊆ G ∧ S.card = min K G.card ∧ ∀ i ∈ S, ∀ j ∈ G \ S, p j ≤ p i

@[simp]
theorem isGroupTopKSet_iff {N : ℕ} (p : Fin N → ℝ) (G : Finset (Fin N)) (K : ℕ)
    (S : Finset (Fin N)) :
    IsGroupTopKSet p G K S ↔
      S ⊆ G ∧ S.card = min K G.card ∧ ∀ i ∈ S, ∀ j ∈ G \ S, p j ≤ p i := by
  rfl

private noncomputable def maxScoreInFinset {N : ℕ} (p : Fin N → ℝ)
    (T : Finset (Fin N)) (hT : T.Nonempty) : ℝ :=
  (T.image p).max' (hT.image p)

private theorem maxScoreFilter_nonempty {N : ℕ} (p : Fin N → ℝ)
    (T : Finset (Fin N)) (hT : T.Nonempty) :
    (T.filter fun i ↦ p i = maxScoreInFinset p T hT).Nonempty := by
  classical
  rcases Finset.mem_image.mp ((T.image p).max'_mem (hT.image p)) with ⟨i, hiT, hpi⟩
  exact ⟨i, Finset.mem_filter.mpr ⟨hiT, hpi⟩⟩

private noncomputable def pickBestInFinset {N : ℕ} (p : Fin N → ℝ)
    (T : Finset (Fin N)) (hT : T.Nonempty) : Fin N := by
  classical
  exact (T.filter fun i ↦ p i = maxScoreInFinset p T hT).min' (maxScoreFilter_nonempty p T hT)

private theorem pickBestInFinset_mem {N : ℕ} (p : Fin N → ℝ)
    (T : Finset (Fin N)) (hT : T.Nonempty) :
    pickBestInFinset p T hT ∈ T := by
  classical
  unfold pickBestInFinset
  exact (Finset.mem_filter.mp (Finset.min'_mem _ (maxScoreFilter_nonempty p T hT))).1

private theorem le_pickBestInFinset {N : ℕ} (p : Fin N → ℝ)
    (T : Finset (Fin N)) (hT : T.Nonempty) {j : Fin N} (hj : j ∈ T) :
    p j ≤ p (pickBestInFinset p T hT) := by
  classical
  have hmem := Finset.min'_mem (T.filter fun i ↦ p i = maxScoreInFinset p T hT)
    (maxScoreFilter_nonempty p T hT)
  have hval : p (pickBestInFinset p T hT) = maxScoreInFinset p T hT :=
    (Finset.mem_filter.mp hmem).2
  rw [hval, maxScoreInFinset]
  exact Finset.le_max' (T.image p) (p j) (Finset.mem_image_of_mem p hj)

private theorem pickBestInFinset_eq_iff {N : ℕ} (p : Fin N → ℝ)
    (T : Finset (Fin N)) (hT : T.Nonempty) (i₀ : Fin N) :
    pickBestInFinset p T hT = i₀ ↔
      i₀ ∈ T ∧ (∀ j ∈ T, p j ≤ p i₀) ∧ (∀ j ∈ T, j < i₀ → p j < p i₀) := by
  classical
  have hmem₁ := Finset.min'_mem (T.filter fun i ↦ p i = maxScoreInFinset p T hT)
    (maxScoreFilter_nonempty p T hT)
  have hval₁ : p (pickBestInFinset p T hT) = maxScoreInFinset p T hT :=
    (Finset.mem_filter.mp hmem₁).2
  constructor
  · rintro rfl
    refine ⟨pickBestInFinset_mem p T hT, fun j hj ↦ le_pickBestInFinset p T hT hj, ?_⟩
    intro j hj hlt
    refine lt_of_le_of_ne (le_pickBestInFinset p T hT hj) fun heq ↦ ?_
    have hjF : j ∈ T.filter (fun i ↦ p i = maxScoreInFinset p T hT) :=
      Finset.mem_filter.mpr ⟨hj, heq.trans hval₁⟩
    exact not_le_of_gt hlt (Finset.min'_le _ j hjF)
  · rintro ⟨hi₀T, hmax, hstrict⟩
    set i₁ := pickBestInFinset p T hT
    have hpeq : p i₁ = p i₀ :=
      le_antisymm (hmax i₁ (pickBestInFinset_mem p T hT)) (le_pickBestInFinset p T hT hi₀T)
    have hi₀F : i₀ ∈ T.filter (fun i ↦ p i = maxScoreInFinset p T hT) :=
      Finset.mem_filter.mpr ⟨hi₀T, hpeq.symm.trans hval₁⟩
    have hle : i₁ ≤ i₀ := Finset.min'_le _ i₀ hi₀F
    refine le_antisymm hle ?_
    by_contra hlt
    exact (hstrict i₁ (pickBestInFinset_mem p T hT) (lt_of_not_ge hlt)).ne hpeq

/-- Canonical deterministic Top-`K` subset of expert group `G`, iteratively selecting the highest
score expert (breaking ties by smallest expert index). -/
noncomputable def groupTopKSet {N : ℕ} (p : Fin N → ℝ) (G : Finset (Fin N)) :
    ℕ → Finset (Fin N)
  | 0 => ∅
  | k + 1 =>
    let S := groupTopKSet p G k
    if h : (G \ S).Nonempty then insert (pickBestInFinset p (G \ S) h) S else S

@[simp]
theorem groupTopKSet_zero {N : ℕ} (p : Fin N → ℝ) (G : Finset (Fin N)) :
    groupTopKSet p G 0 = ∅ := by
  rfl

/-- Explicit score-and-index tie-breaking characterization of one step of `groupTopKSet`. -/
theorem groupTopKSet_succ_eq_iff {N : ℕ} (p : Fin N → ℝ) (G : Finset (Fin N)) (k : ℕ)
    (S : Finset (Fin N)) :
    groupTopKSet p G (k + 1) = S ↔
      let T := groupTopKSet p G k
      (G \ T = ∅ ∧ T = S) ∨
        ∃ i₀ ∈ G \ T,
          (∀ j ∈ G \ T, p j ≤ p i₀) ∧
          (∀ j ∈ G \ T, j < i₀ → p j < p i₀) ∧
          insert i₀ T = S := by
  dsimp only [groupTopKSet]
  set T := groupTopKSet p G k
  split_ifs with hne
  · constructor
    · intro hS
      refine Or.inr ⟨pickBestInFinset p (G \ T) hne, pickBestInFinset_mem p (G \ T) hne,
        fun j hj ↦ le_pickBestInFinset p (G \ T) hne hj, ?_, hS⟩
      exact ((pickBestInFinset_eq_iff p (G \ T) hne _).mp rfl).2.2
    · rintro (⟨hemp, _⟩ | ⟨i₀, hi₀, hmax, hmin, hS⟩)
      · exact absurd hemp hne.ne_empty
      · rwa [(pickBestInFinset_eq_iff p (G \ T) hne i₀).mpr ⟨hi₀, hmax, hmin⟩]
  · have hemp : G \ T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    constructor
    · intro hS
      exact Or.inl ⟨hemp, hS⟩
    · rintro (⟨_, hS⟩ | ⟨i₀, hi₀, _⟩)
      · exact hS
      · rw [hemp] at hi₀
        exact absurd hi₀ (Finset.notMem_empty i₀)

/-- `groupTopKSet p G K` is always a subset of `G`. -/
theorem groupTopKSet_subset {N : ℕ} (p : Fin N → ℝ) (G : Finset (Fin N)) (K : ℕ) :
    groupTopKSet p G K ⊆ G := by
  induction K with
  | zero => exact Finset.empty_subset G
  | succ k ih =>
    simp only [groupTopKSet]
    split_ifs with h
    · refine Finset.insert_subset ?_ ih
      exact (Finset.mem_sdiff.mp (pickBestInFinset_mem p (G \ groupTopKSet p G k) h)).1
    · exact ih

/-- `groupTopKSet p G K` selects `min K G.card` experts. -/
@[simp]
theorem card_groupTopKSet {N : ℕ} (p : Fin N → ℝ) (G : Finset (Fin N)) (K : ℕ) :
    (groupTopKSet p G K).card = min K G.card := by
  induction K with
  | zero => simp
  | succ k ih =>
    have hsub : groupTopKSet p G k ⊆ G := groupTopKSet_subset p G k
    simp only [groupTopKSet]
    split_ifs with hne
    · have hcard_lt : (groupTopKSet p G k).card < G.card := by
        have hsdiff : 0 < (G \ groupTopKSet p G k).card := hne.card_pos
        rw [Finset.card_sdiff_of_subset hsub] at hsdiff
        omega
      have hnotMem : pickBestInFinset p (G \ groupTopKSet p G k) hne ∉ groupTopKSet p G k :=
        (Finset.mem_sdiff.mp (pickBestInFinset_mem p (G \ groupTopKSet p G k) hne)).2
      rw [Finset.card_insert_of_notMem hnotMem]
      omega
    · have hsdiff_zero : (G \ groupTopKSet p G k).card = 0 := by
        rw [Finset.card_eq_zero]
        exact Finset.not_nonempty_iff_eq_empty.mp hne
      rw [Finset.card_sdiff_of_subset hsub] at hsdiff_zero
      have hcard_le : G.card ≤ (groupTopKSet p G k).card := by omega
      omega

/-- `groupTopKSet p G K` satisfies the Top-`K` threshold property `IsGroupTopKSet p G K`. -/
theorem isGroupTopKSet_groupTopKSet {N : ℕ} (p : Fin N → ℝ) (G : Finset (Fin N)) (K : ℕ) :
    IsGroupTopKSet p G K (groupTopKSet p G K) := by
  refine ⟨groupTopKSet_subset p G K, card_groupTopKSet p G K, ?_⟩
  induction K with
  | zero => simp
  | succ k ih =>
    simp only [groupTopKSet]
    split_ifs with h
    · intro i hi j hj
      have hjG : j ∈ G := (Finset.mem_sdiff.mp hj).1
      have hjNotIns : j ∉ insert (pickBestInFinset p (G \ groupTopKSet p G k) h)
          (groupTopKSet p G k) := (Finset.mem_sdiff.mp hj).2
      have hjNotS : j ∉ groupTopKSet p G k := fun hmem ↦ hjNotIns (Finset.mem_insert_of_mem hmem)
      have hjSdiff : j ∈ G \ groupTopKSet p G k := Finset.mem_sdiff.mpr ⟨hjG, hjNotS⟩
      rcases Finset.mem_insert.mp hi with rfl | hiS
      · exact le_pickBestInFinset p (G \ groupTopKSet p G k) h hjSdiff
      · exact ih i hiS j hjSdiff
    · exact ih

/-- When a subset `S ⊆ G` of size `min K G.card` is strictly separated from `G \ S` in score,
`groupTopKSet p G K` equals `S` uniquely (independent of tie-breaking). -/
theorem groupTopKSet_eq_of_strict {N : ℕ} (p : Fin N → ℝ) (G : Finset (Fin N)) (K : ℕ)
    {S : Finset (Fin N)} (hsub : S ⊆ G) (hcard : S.card = min K G.card)
    (hstrict : ∀ i ∈ S, ∀ j ∈ G \ S, p j < p i) :
    groupTopKSet p G K = S := by
  obtain ⟨hTsub, hTcard, hTle⟩ := isGroupTopKSet_groupTopKSet p G K
  by_contra hne
  have hnotSub : ¬S ⊆ groupTopKSet p G K := fun hST ↦
    hne (Finset.eq_of_subset_of_card_le hST (by omega)).symm
  rcases Finset.not_subset.mp hnotSub with ⟨i, hiS, hiNotT⟩
  have hnotSub' : ¬groupTopKSet p G K ⊆ S := fun hTS ↦
    hne (Finset.eq_of_subset_of_card_le hTS (by omega))
  rcases Finset.not_subset.mp hnotSub' with ⟨j, hjT, hjNotS⟩
  have hlt : p j < p i := hstrict i hiS j (Finset.mem_sdiff.mpr ⟨hTsub hjT, hjNotS⟩)
  have hle : p i ≤ p j := hTle j hjT i (Finset.mem_sdiff.mpr ⟨hsub hiS, hiNotT⟩)
  exact not_lt_of_ge hle hlt

/-- Global Top-`K` subset of `Fin N`. -/
noncomputable def topKSet {N : ℕ} (p : Fin N → ℝ) (K : ℕ) : Finset (Fin N) :=
  groupTopKSet p Finset.univ K

theorem topKSet_def {N : ℕ} (p : Fin N → ℝ) (K : ℕ) :
    topKSet p K = groupTopKSet p Finset.univ K := by
  rfl

@[simp]
theorem card_topKSet {N : ℕ} (p : Fin N → ℝ) (K : ℕ) :
    (topKSet p K).card = min K N := by
  simp [topKSet]

end Papers.arxiv_2605_08292
