module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuki Okamura, "The Moran--Hutchinson
   formula in semimetric spaces", arXiv:2608.16817, https://arxiv.org/abs/2608.16817v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_16817.InvariantMeasure

/-!
# Contracting Similitudes, Ball Surjectivity, and Minimal Cut-Sets in Semimetric Spaces

This module formalizes the shared geometric and symbolic infrastructure of Sections 4 and 5 of
Kazuki Okamura, *The Moran--Hutchinson formula in semimetric spaces* (`arXiv:2608.16817v1`):
- Local geometric doubling (`Papers.arxiv_2608_16817.IsLocallySemimetricDoubling`, Remark 4.3)
  and the uniform cardinality bound on pairwise disjoint ball-sandwiched families intersecting a
  small-diameter set (`Papers.arxiv_2608_16817.exists_disjoint_sandwiched_card_bound`).
- The open set condition (`Papers.arxiv_2608_16817.OpenSetCondition`) and contracting surjective
  similitude systems (`IsContractingSimilitudeSystem`), together with the attractor closure
  inclusion $K \subseteq
  \overline{V}$ (`Papers.arxiv_2608_16817.attractor_subset_closure_openSet`).
- Word contraction products `wordProd`, exact ball equivariance
  $B(f_\sigma(x), \delta r_\sigma) = f_\sigma(B(x, \delta))$
  (`Papers.arxiv_2608_16817.semimetricBall_wordMap_eq`), and
  openness and homeomorphism properties of `wordMap f σ`.
- Symbolic prefix incomparability (`Papers.arxiv_2608_16817.WordsIncomparable`), cut-sets and
  minimal cut-sets (`Papers.arxiv_2608_16817.IsCutSet`,
  `Papers.arxiv_2608_16817.IsMinimalCutSet`), finiteness of minimal cut-sets on finite
  alphabets, the minimal cut-set measure identity
  (`invariantMeasure_minimalCutSet`), pairwise disjointness of $f_\sigma(V)$ along incomparable
  words, and the scale cut-sets $\Pi_\rho$ and $\Pi_b$ (`Papers.arxiv_2608_16817.scaleCutSet`).
-/

public section

open Filter Function MeasureTheory Metric Set Topology TopologicalSpace
open scoped ENNReal NNReal

namespace Papers.arxiv_2608_16817

/-! ### Local geometric doubling and disjoint ball-sandwiched families -/

section DisjointSandwichedBound

variable {X : Type*}

/-- A semimetric $c$ on $X$ satisfies *local geometric doubling* if there exist $N_0 \in
\mathbb{N}$ and $r_0 > 0$ such that every ball $B_c(x, r)$ with $0 < r < r_0$ is covered by at
most $N_0$ balls of radius $r / 2$. -/
def IsLocallySemimetricDoubling (c : X → X → ℝ) : Prop :=
  ∃ N₀ : ℕ, ∃ r₀ > 0, ∀ (x : X) {r : ℝ}, 0 < r → r < r₀ →
    ∃ s : Finset X, s.card ≤ N₀ ∧ semimetricBall c x r ⊆ ⋃ y ∈ s, semimetricBall c y (r / 2)

/-- Equational unfolding of `IsLocallySemimetricDoubling`. -/
theorem isLocallySemimetricDoubling_def (c : X → X → ℝ) :
    IsLocallySemimetricDoubling c =
      (∃ N₀ : ℕ, ∃ r₀ > 0, ∀ (x : X) {r : ℝ}, 0 < r → r < r₀ →
        ∃ s : Finset X, s.card ≤ N₀ ∧
          semimetricBall c x r ⊆ ⋃ y ∈ s, semimetricBall c y (r / 2)) := by rfl

/-- Logical characterization of `IsLocallySemimetricDoubling`. -/
@[simp]
theorem isLocallySemimetricDoubling_iff {c : X → X → ℝ} :
    IsLocallySemimetricDoubling c ↔
      ∃ N₀ : ℕ, ∃ r₀ > 0, ∀ (x : X) {r : ℝ}, 0 < r → r < r₀ →
        ∃ s : Finset X, s.card ≤ N₀ ∧
          semimetricBall c x r ⊆ ⋃ y ∈ s, semimetricBall c y (r / 2) := by rfl

/-- Global geometric doubling implies local geometric doubling with the same doubling constant. -/
theorem IsSemimetricDoubling.isLocallySemimetricDoubling {c : X → X → ℝ}
    (hd : IsSemimetricDoubling c) : IsLocallySemimetricDoubling c := by
  obtain ⟨N₀, hN₀⟩ := isSemimetricDoubling_iff.mp hd
  exact isLocallySemimetricDoubling_iff.mpr ⟨N₀, 1, one_pos, fun x _ hr _ ↦ hN₀ x hr⟩

/-- Iterated dyadic covering under local geometric doubling: if every ball of radius $r \in
(0, r_0)$ is covered by at most $N_0$ balls of radius $r / 2$, then it is covered by at most
$N_0^k$ balls of radius $r / 2^k$. -/
theorem exists_ball_cover_pow_of_local_doubling {c : X → X → ℝ} {N₀ : ℕ} {r₀ : ℝ}
    (hdoub : ∀ (x : X) {r : ℝ}, 0 < r → r < r₀ →
      ∃ s : Finset X, s.card ≤ N₀ ∧ semimetricBall c x r ⊆ ⋃ y ∈ s, semimetricBall c y (r / 2))
    (k : ℕ) (x : X) {r : ℝ} (hr : 0 < r) (hr₀ : r < r₀) :
    ∃ s : Finset X, s.card ≤ N₀ ^ k ∧
      semimetricBall c x r ⊆ ⋃ y ∈ s, semimetricBall c y (r / 2 ^ k) := by
  classical
  induction k generalizing x r with
  | zero => exact ⟨{x}, by simp, fun y hy ↦ by simpa using hy⟩
  | succ k ih =>
    obtain ⟨s₁, hs₁_card, hs₁_cov⟩ := hdoub x hr hr₀
    choose f hf_card hf_cov using fun y : X ↦ ih y (half_pos hr) ((half_lt_self hr).trans hr₀)
    refine ⟨s₁.biUnion f, ?_, fun z hz ↦ ?_⟩
    · calc (s₁.biUnion f).card ≤ ∑ y ∈ s₁, (f y).card := Finset.card_biUnion_le
        _ ≤ ∑ _ ∈ s₁, N₀ ^ k := Finset.sum_le_sum fun y _ ↦ hf_card y
        _ = s₁.card * N₀ ^ k := by simp
        _ ≤ N₀ * N₀ ^ k := Nat.mul_le_mul_right _ hs₁_card
        _ = N₀ ^ (k + 1) := by rw [pow_succ']
    · obtain ⟨y, hys₁, hzy⟩ := mem_iUnion₂.mp (hs₁_cov hz)
      obtain ⟨w, hwf, hzw⟩ := mem_iUnion₂.mp (hf_cov y hzy)
      have hdiv : r / 2 / 2 ^ k = r / 2 ^ (k + 1) := by rw [pow_succ', div_div]
      rw [hdiv] at hzw
      exact mem_iUnion₂.mpr ⟨w, Finset.mem_biUnion.mpr ⟨y, hys₁, hwf⟩, hzw⟩

/-- Under strong regularity and local geometric doubling with constant $N_0$ below radius $r_0 >
0$, for every $0 < a < b$ there exist $n_0 \in \mathbb{N}$ and $R_0 > 0$ such that for all
$r \in (0, R_0)$, any pairwise disjoint family $W_1, \dots, W_N \subseteq X$ with each $W_i$
containing an $ar$-ball, contained in a $br$-ball, and meeting a common set $A$ of diameter at
most $r$ has cardinality $N \le N_0^{n_0}$. -/
theorem exists_disjoint_sandwiched_card_bound_of_local_doubling {c : X → X → ℝ}
    (hstrong : IsStronglyRegularSemimetric c) {N₀ : ℕ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hdoub : ∀ (x : X) {r : ℝ}, 0 < r → r < r₀ →
      ∃ s : Finset X, s.card ≤ N₀ ∧ semimetricBall c x r ⊆ ⋃ y ∈ s, semimetricBall c y (r / 2))
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ (n₀ : ℕ) (R₀ : ℝ), 0 < R₀ ∧
      ∀ {r : ℝ}, 0 < r → r < R₀ →
        ∀ {N : ℕ} (W : Fin N → Set X), Pairwise (Disjoint on W) →
          (∀ i, (∃ y, semimetricBall c y (a * r) ⊆ W i) ∧
            (∃ z, W i ⊆ semimetricBall c z (b * r))) →
          (∃ A : Set X, semimetricDiam c A ≤ ENNReal.ofReal r ∧
            ∀ i, (A ∩ W i).Nonempty) →
          N ≤ N₀ ^ n₀ := by
  classical
  obtain ⟨hc, C₀, hC₀_pos, R₁, hR₁_pos, hmod⟩ := isStronglyRegularSemimetric_iff.mp hstrong
  have hb_pos : 0 < b := ha.trans hab
  let C₁ : ℝ := C₀ + 1
  have hC₁_gt : 1 < C₁ := by dsimp [C₁]; linarith
  have hC₁_pos : 0 < C₁ := zero_lt_one.trans hC₁_gt
  have htri : ∀ {t : ℝ}, 0 < t → t < R₁ → ∀ {p q u : X}, c p q ≤ t → c q u ≤ t →
      c p u < C₁ * t := by
    intro t ht0 htR p q u hpq hqu
    have h1 := (ofReal_le_semimetricTriangleModulus hpq hqu).trans (hmod t ht0 htR)
    have h2 : c p u ≤ C₀ * t := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
    exact h2.trans_lt (by dsimp [C₁]; nlinarith)
  let Cb : ℝ := C₁ * (1 + C₁ * b)
  have hCb_pos : 0 < Cb := by positivity
  obtain ⟨n₀, hn₀⟩ := pow_unbounded_of_one_lt (C₁ * Cb / a) one_lt_two
  have hscale_lt : C₁ * (Cb / (2 : ℝ) ^ n₀) < a := by
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n₀ := by positivity
    rw [div_lt_iff₀ ha] at hn₀
    calc C₁ * (Cb / (2 : ℝ) ^ n₀) = C₁ * Cb / (2 : ℝ) ^ n₀ := by ring
      _ < a := (div_lt_iff₀ hpow_pos).mpr (by linarith)
  let R₀ : ℝ := min (R₁ / Cb) (r₀ / Cb)
  have hR₀_pos : 0 < R₀ := lt_min (div_pos hR₁_pos hCb_pos) (div_pos hr₀ hCb_pos)
  refine ⟨n₀, R₀, hR₀_pos, fun {r} hr0_lt hrR₀ {N} W hdisj hsand ⟨A, hAdiam, hAW⟩ ↦ ?_⟩
  by_contra! hN_gt
  obtain ⟨x, hxA, _⟩ := hAW ⟨0, (Nat.zero_le _).trans_lt hN_gt⟩
  have hCbr_lt_R₁ : Cb * r < R₁ := by
    have hlt : r < R₁ / Cb := hrR₀.trans_le (min_le_left _ _)
    rwa [lt_div_iff₀ hCb_pos, mul_comm] at hlt
  have hCbr_lt_r₀ : Cb * r < r₀ := by
    have hlt : r < r₀ / Cb := hrR₀.trans_le (min_le_right _ _)
    rwa [lt_div_iff₀ hCb_pos, mul_comm] at hlt
  have h1Cb_pos : 0 < 1 + C₁ * b := by positivity
  have ht₁_lt_R₁ : (1 + C₁ * b) * r < R₁ :=
    (mul_lt_mul_of_pos_right (lt_mul_of_one_lt_left h1Cb_pos hC₁_gt) hr0_lt).trans hCbr_lt_R₁
  have hbr_lt_R₁ : b * r < R₁ :=
    (mul_lt_mul_of_pos_right (by nlinarith : b < 1 + C₁ * b) hr0_lt).trans ht₁_lt_R₁
  choose y hy_sub using fun i : Fin N ↦ (hsand i).1
  choose z hz_sub using fun i : Fin N ↦ (hsand i).2
  have hW_sub : ∀ i : Fin N, W i ⊆ semimetricBall c x (Cb * r) := by
    intro i w hw
    obtain ⟨xi, hxiA, hxiW⟩ := hAW i
    have hxxi : c x xi ≤ r := (ENNReal.ofReal_le_ofReal_iff hr0_lt.le).mp
      ((ofReal_le_semimetricDiam hxA hxiA).trans hAdiam)
    have hxiw : c xi w < C₁ * (b * r) :=
      htri (mul_pos hb_pos hr0_lt) hbr_lt_R₁ (by rw [hc.comm]; exact (hz_sub i hxiW).le)
        (hz_sub i hw).le
    have hxw := htri (p := x) (q := xi) (u := w) (mul_pos h1Cb_pos hr0_lt) ht₁_lt_R₁
      (hxxi.trans (le_mul_of_one_le_left hr0_lt.le (by linarith [mul_pos hC₁_pos hb_pos])))
      (hxiw.le.trans (by nlinarith))
    rw [mem_semimetricBall_iff]
    exact hxw.trans_eq (by ring)
  obtain ⟨s, hs_card, hs_cov⟩ :=
    exists_ball_cover_pow_of_local_doubling hdoub n₀ x (mul_pos hCb_pos hr0_lt) hCbr_lt_r₀
  have hy_cov : ∀ i : Fin N, ∃ v : s, y i ∈ semimetricBall c v.1 (Cb * r / 2 ^ n₀) := fun i ↦ by
    have hy_in := hW_sub i (hy_sub i (mem_semimetricBall_self hc (y i) (mul_pos ha hr0_lt)))
    obtain ⟨v, hvs, hyv⟩ := mem_iUnion₂.mp (hs_cov hy_in)
    exact ⟨⟨v, hvs⟩, hyv⟩
  choose g hg using hy_cov
  have hcard_lt : Fintype.card s < Fintype.card (Fin N) := by
    simpa [Fintype.card_coe] using hs_card.trans_lt hN_gt
  obtain ⟨i, j, hij, hgij⟩ := Fintype.exists_ne_map_eq_of_card_lt g hcard_lt
  have hvi : c (g i).1 (y i) < Cb * r / 2 ^ n₀ := hg i
  have hvj : c (g i).1 (y j) < Cb * r / 2 ^ n₀ := by rw [hgij]; exact hg j
  have ht₂_lt_R₁ : Cb * r / (2 : ℝ) ^ n₀ < R₁ :=
    (div_le_self (by positivity) (one_le_pow₀ one_le_two)).trans_lt hCbr_lt_R₁
  have hyij : c (y i) (y j) < a * r := by
    have h1 := htri (by positivity) ht₂_lt_R₁ (by rw [hc.comm]; exact hvi.le) hvj.le
    calc c (y i) (y j) < C₁ * (Cb * r / (2 : ℝ) ^ n₀) := h1
      _ = C₁ * (Cb / (2 : ℝ) ^ n₀) * r := by ring
      _ < a * r := mul_lt_mul_of_pos_right hscale_lt hr0_lt
  exact Set.disjoint_left.mp (hdisj hij) (hy_sub i hyij)
    (hy_sub j (mem_semimetricBall_self hc (y j) (mul_pos ha hr0_lt)))

/-- Under strong regularity and global geometric doubling with constant $N_0$, for every
$0 < a < b$ there exist $n_0 \in \mathbb{N}$ and $R_0 > 0$ such that for all $r \in (0, R_0)$,
any pairwise disjoint family $W_1, \dots, W_N \subseteq X$ with each $W_i$ containing an
$ar$-ball, contained in a $br$-ball, and meeting a common set $A$ of diameter at most $r$ has
cardinality $N \le N_0^{n_0}$. -/
theorem exists_disjoint_sandwiched_card_bound {c : X → X → ℝ}
    (hstrong : IsStronglyRegularSemimetric c) {N₀ : ℕ}
    (hdoub : ∀ (x : X) {r : ℝ}, 0 < r →
      ∃ s : Finset X, s.card ≤ N₀ ∧ semimetricBall c x r ⊆ ⋃ y ∈ s, semimetricBall c y (r / 2))
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ (n₀ : ℕ) (R₀ : ℝ), 0 < R₀ ∧
      ∀ {r : ℝ}, 0 < r → r < R₀ →
        ∀ {N : ℕ} (W : Fin N → Set X), Pairwise (Disjoint on W) →
          (∀ i, (∃ y, semimetricBall c y (a * r) ⊆ W i) ∧
            (∃ z, W i ⊆ semimetricBall c z (b * r))) →
          (∃ A : Set X, semimetricDiam c A ≤ ENNReal.ofReal r ∧
            ∀ i, (A ∩ W i).Nonempty) →
          N ≤ N₀ ^ n₀ :=
  exists_disjoint_sandwiched_card_bound_of_local_doubling hstrong one_pos
    (fun x _ hr _ ↦ hdoub x hr) ha hab

end DisjointSandwichedBound

/-! ### Open set condition, contracting similitudes, and attractor inclusion -/

section SimilitudesAndOpenSet

variable {X : Type*}

/-- The *open set condition* for a finite family $\{f_j\}_{j=1}^\ell$ on a semimetric space
$(X, c)$: there exists a nonempty, bounded, open subset $V \subseteq X$ such that
$\bigcup_{j=1}^\ell f_j(V) \subseteq V$ and $f_i(V) \cap f_j(V) = \emptyset$ for $i \ne j$. -/
def OpenSetCondition (c : X → X → ℝ) {ℓ : ℕ} (f : Fin ℓ → X → X) : Prop :=
  ∃ V : Set X, V.Nonempty ∧ IsSemimetricBounded c V ∧ @IsOpen X (semimetricTopology c) V ∧
    (⋃ j : Fin ℓ, f j '' V) ⊆ V ∧ Pairwise (fun i j : Fin ℓ ↦ Disjoint (f i '' V) (f j '' V))

/-- Equational unfolding of `OpenSetCondition`. -/
theorem openSetCondition_def (c : X → X → ℝ) {ℓ : ℕ} (f : Fin ℓ → X → X) :
    OpenSetCondition c f =
      (∃ V : Set X, V.Nonempty ∧ IsSemimetricBounded c V ∧ @IsOpen X (semimetricTopology c) V ∧
        (⋃ j : Fin ℓ, f j '' V) ⊆ V ∧
          Pairwise (fun i j : Fin ℓ ↦ Disjoint (f i '' V) (f j '' V))) := by rfl

/-- Logical characterization of `OpenSetCondition`. -/
@[simp]
theorem openSetCondition_iff {c : X → X → ℝ} {ℓ : ℕ} {f : Fin ℓ → X → X} :
    OpenSetCondition c f ↔
      ∃ V : Set X, V.Nonempty ∧ IsSemimetricBounded c V ∧ @IsOpen X (semimetricTopology c) V ∧
        (⋃ j : Fin ℓ, f j '' V) ⊆ V ∧
          Pairwise (fun i j : Fin ℓ ↦ Disjoint (f i '' V) (f j '' V)) := by rfl

/-- A finite family $\{f_j\}_{j=1}^\ell$ with ratios $r_j$ is a *contracting surjective
similitude system* on $(X, c)$ if each $f_j$ is surjective, $0 < r_j < 1$, and
$c(f_j(x_1), f_j(x_2)) = r_j c(x_1, x_2)$ for all $x_1, x_2 \in X$. -/
def IsContractingSimilitudeSystem (c : X → X → ℝ) {ℓ : ℕ} (f : Fin ℓ → X → X)
    (r : Fin ℓ → ℝ) : Prop :=
  ∀ j : Fin ℓ, Function.Surjective (f j) ∧ 0 < r j ∧ r j < 1 ∧
    ∀ x₁ x₂ : X, c (f j x₁) (f j x₂) = r j * c x₁ x₂

/-- Equational unfolding of `IsContractingSimilitudeSystem`. -/
theorem isContractingSimilitudeSystem_def (c : X → X → ℝ) {ℓ : ℕ} (f : Fin ℓ → X → X)
    (r : Fin ℓ → ℝ) :
    IsContractingSimilitudeSystem c f r =
      (∀ j : Fin ℓ, Function.Surjective (f j) ∧ 0 < r j ∧ r j < 1 ∧
        ∀ x₁ x₂ : X, c (f j x₁) (f j x₂) = r j * c x₁ x₂) := by rfl

/-- Logical characterization of `IsContractingSimilitudeSystem`. -/
@[simp]
theorem isContractingSimilitudeSystem_iff {c : X → X → ℝ} {ℓ : ℕ} {f : Fin ℓ → X → X}
    {r : Fin ℓ → ℝ} :
    IsContractingSimilitudeSystem c f r ↔
      ∀ j : Fin ℓ, Function.Surjective (f j) ∧ 0 < r j ∧ r j < 1 ∧
        ∀ x₁ x₂ : X, c (f j x₁) (f j x₂) = r j * c x₁ x₂ := by rfl

/-- Surjectivity of the $j$-th map in a contracting similitude system. -/
theorem IsContractingSimilitudeSystem.surjective {c : X → X → ℝ} {ℓ : ℕ} {f : Fin ℓ → X → X}
    {r : Fin ℓ → ℝ} (hsim : IsContractingSimilitudeSystem c f r) (j : Fin ℓ) :
    Function.Surjective (f j) := (hsim j).1

/-- Positivity $0 < r_j$ of the $j$-th contraction ratio. -/
theorem IsContractingSimilitudeSystem.ratio_pos {c : X → X → ℝ} {ℓ : ℕ} {f : Fin ℓ → X → X}
    {r : Fin ℓ → ℝ} (hsim : IsContractingSimilitudeSystem c f r) (j : Fin ℓ) :
    0 < r j := (hsim j).2.1

/-- Contraction bound $r_j < 1$ of the $j$-th ratio. -/
theorem IsContractingSimilitudeSystem.ratio_lt_one {c : X → X → ℝ} {ℓ : ℕ} {f : Fin ℓ → X → X}
    {r : Fin ℓ → ℝ} (hsim : IsContractingSimilitudeSystem c f r) (j : Fin ℓ) :
    r j < 1 := (hsim j).2.2.1

/-- Distance scaling $c(f_j(x_1), f_j(x_2)) = r_j c(x_1, x_2)$. -/
theorem IsContractingSimilitudeSystem.similitude {c : X → X → ℝ} {ℓ : ℕ} {f : Fin ℓ → X → X}
    {r : Fin ℓ → ℝ} (hsim : IsContractingSimilitudeSystem c f r) (j : Fin ℓ) (x₁ x₂ : X) :
    c (f j x₁) (f j x₂) = r j * c x₁ x₂ := (hsim j).2.2.2 x₁ x₂

/-- Linear comparison function $t \mapsto r_j t$ of a contracting similitude is a
right-continuous comparison function. -/
theorem IsContractingSimilitudeSystem.isRightContinuousComparisonFunction {c : X → X → ℝ} {ℓ : ℕ}
    {f : Fin ℓ → X → X} {r : Fin ℓ → ℝ} (hsim : IsContractingSimilitudeSystem c f r) (j : Fin ℓ) :
    IsRightContinuousComparisonFunction (fun t ↦ r j * t) :=
  isRightContinuousComparisonFunction_const_mul (hsim.ratio_pos j).le (hsim.ratio_lt_one j)

/-- Each map $f_j$ in a contracting similitude system is a semimetric $\phi_j$-contraction for
$\phi_j(t) = r_j t$. -/
theorem IsContractingSimilitudeSystem.isSemimetricPhiContraction {c : X → X → ℝ} {ℓ : ℕ}
    {f : Fin ℓ → X → X} {r : Fin ℓ → ℝ} (hsim : IsContractingSimilitudeSystem c f r) (j : Fin ℓ) :
    IsSemimetricPhiContraction c (fun t ↦ r j * t) (f j) :=
  isSemimetricPhiContraction_iff.mpr
    ⟨(hsim.isRightContinuousComparisonFunction j).isComparisonFunction,
      fun x₁ x₂ ↦ (hsim.similitude j x₁ x₂).le⟩

/-- On any semimetric space, each map $f_j$ of a contracting similitude system is injective. -/
theorem IsContractingSimilitudeSystem.injective {c : X → X → ℝ} {ℓ : ℕ} {f : Fin ℓ → X → X}
    {r : Fin ℓ → ℝ} (hsim : IsContractingSimilitudeSystem c f r) (hc : IsSemimetric c)
    (j : Fin ℓ) : Function.Injective (f j) := by
  intro x₁ x₂ hfx
  have h0 : r j * c x₁ x₂ = 0 := by rw [← hsim.similitude j x₁ x₂, hfx, hc.self]
  exact hc.eq_of_eq_zero ((mul_eq_zero.mp h0).resolve_left (hsim.ratio_pos j).ne')

/-- On any semimetric space, each map $f_j$ of a contracting similitude system is bijective. -/
theorem IsContractingSimilitudeSystem.bijective {c : X → X → ℝ} {ℓ : ℕ} {f : Fin ℓ → X → X}
    {r : Fin ℓ → ℝ} (hsim : IsContractingSimilitudeSystem c f r) (hc : IsSemimetric c)
    (j : Fin ℓ) : Function.Bijective (f j) :=
  ⟨hsim.injective hc j, hsim.surjective j⟩

/-- Minimum contraction ratio $r_{\min} = \min_j r_j$. -/
def minRatio {ℓ : ℕ} [NeZero ℓ] (r : Fin ℓ → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty r

/-- Equational unfolding of `minRatio`. -/
theorem minRatio_def {ℓ : ℕ} [NeZero ℓ] (r : Fin ℓ → ℝ) :
    minRatio r = Finset.univ.inf' Finset.univ_nonempty r := by rfl

/-- Maximum contraction ratio $r_{\max} = \max_j r_j$. -/
def maxRatio {ℓ : ℕ} [NeZero ℓ] (r : Fin ℓ → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty r

/-- Equational unfolding of `maxRatio`. -/
theorem maxRatio_def {ℓ : ℕ} [NeZero ℓ] (r : Fin ℓ → ℝ) :
    maxRatio r = Finset.univ.sup' Finset.univ_nonempty r := by rfl

/-- Lower bound $r_{\min} \le r_j$. -/
theorem minRatio_le {ℓ : ℕ} [NeZero ℓ] (r : Fin ℓ → ℝ) (j : Fin ℓ) :
    minRatio r ≤ r j :=
  Finset.inf'_le r (Finset.mem_univ j)

/-- Positivity $0 < r_{\min}$ when all $r_j > 0$. -/
theorem minRatio_pos {ℓ : ℕ} [NeZero ℓ] {r : Fin ℓ → ℝ} (hr : ∀ j, 0 < r j) :
    0 < minRatio r :=
  (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hr j

/-- Upper bound $r_j \le r_{\max}$. -/
theorem le_maxRatio {ℓ : ℕ} [NeZero ℓ] (r : Fin ℓ → ℝ) (j : Fin ℓ) :
    r j ≤ maxRatio r :=
  Finset.le_sup' r (Finset.mem_univ j)

/-- Positivity $0 < r_{\max}$ when all $r_j > 0$. -/
theorem maxRatio_pos {ℓ : ℕ} [NeZero ℓ] {r : Fin ℓ → ℝ} (hr : ∀ j, 0 < r j) :
    0 < maxRatio r :=
  (hr 0).trans_le (le_maxRatio r 0)

/-- Contraction bound $r_{\max} < 1$ when all $r_j < 1$. -/
theorem maxRatio_lt_one {ℓ : ℕ} [NeZero ℓ] {r : Fin ℓ → ℝ} (hr : ∀ j, r j < 1) :
    maxRatio r < 1 :=
  (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun j _ ↦ hr j

/-- Comparison $r_{\min} \le r_{\max}$. -/
theorem minRatio_le_maxRatio {ℓ : ℕ} [NeZero ℓ] (r : Fin ℓ → ℝ) :
    minRatio r ≤ maxRatio r :=
  (minRatio_le r 0).trans (le_maxRatio r 0)

/-- Contraction bound $r_{\min} < 1$ when all $r_j < 1$. -/
theorem minRatio_lt_one {ℓ : ℕ} [NeZero ℓ] {r : Fin ℓ → ℝ} (hr : ∀ j, r j < 1) :
    minRatio r < 1 :=
  (minRatio_le_maxRatio r).trans_lt (maxRatio_lt_one hr)

/-- Forward invariance of $V$ under finite-word compositions when $\bigcup_j f_j(V) \subseteq V$.
-/
theorem wordMap_image_subset_of_iUnion_subset {ℓ : ℕ} {f : Fin ℓ → X → X} {V : Set X}
    (hV : (⋃ j : Fin ℓ, f j '' V) ⊆ V) (w : List (Fin ℓ)) :
    wordMap f w '' V ⊆ V := by
  induction w with
  | nil => simp
  | cons j w ih =>
    simp only [wordMap_cons, image_comp]
    exact (image_mono ih).trans ((subset_iUnion (fun i : Fin ℓ ↦ f i '' V) j).trans hV)

/-- For any nonempty subset $V \subseteq X$ satisfying $\bigcup_{j=1}^\ell f_j(V) \subseteq V$
under a family of right-continuous semimetric $\phi_j$-contractions on a regular normal
semimetric space, the attractor $K$ satisfies $K \subseteq \overline{V}$. -/
theorem attractor_subset_closure_openSet {c : X → X → ℝ} (hc : IsRegularSemimetric c)
    (hnorm : IsNormalSemimetric c) {ℓ : ℕ} [NeZero ℓ]
    {f : Fin ℓ → X → X} {φ : Fin ℓ → ℝ → ℝ}
    (hφ : ∀ j, IsRightContinuousComparisonFunction (φ j))
    (hf : ∀ j, IsSemimetricPhiContraction c (φ j) (f j))
    {K : @NonemptyCompacts X (semimetricTopology c)}
    (hK : (K : Set X) = ⋃ j : Fin ℓ, f j '' (K : Set X))
    {V : Set X} (hV_ne : V.Nonempty) (hV_inv : (⋃ j : Fin ℓ, f j '' V) ⊆ V) :
    (K : Set X) ⊆ @closure X (semimetricTopology c) V := by
  let _ : TopologicalSpace X := semimetricTopology c
  obtain ⟨v₀, hv₀⟩ := hV_ne
  have hdiam_lt : semimetricDiam c ((K : Set X) ∪ {v₀}) < ⊤ :=
    semimetricDiam_lt_top_of_isCompact hc hnorm (K.isCompact.union isCompact_singleton)
  let M : ℝ := (semimetricDiam c ((K : Set X) ∪ {v₀})).toReal
  have hM_nonneg : 0 ≤ M := ENNReal.toReal_nonneg
  let ψ := supComparisonFunction φ
  have hψ : IsComparisonFunction ψ :=
    (isRightContinuousComparisonFunction_supComparisonFunction hφ).isComparisonFunction
  intro x hxK
  obtain ⟨ξ, hξ⟩ := (codingMap_continuous_and_surjective hc hnorm hφ hf hK).2 ⟨x, hxK⟩
  have hΨξ : (codingMap hc hnorm hφ hf hK ξ : X) = x := congrArg Subtype.val hξ
  rw [mem_closure_semimetricTopology_iff_seq hc]
  refine ⟨fun n ↦ wordMap f (prefixWord ξ n) v₀, fun n ↦ ?_, ?_⟩
  · exact wordMap_image_subset_of_iUnion_subset hV_inv (prefixWord ξ n)
      (mem_image_of_mem _ hv₀)
  · refine squeeze_zero (fun n ↦ hc.isSemimetric.nonneg _ _) (fun n ↦ ?_)
      (hψ.tendsto_iterate_of_nonneg hM_nonneg)
    have hx_mem : x ∈ wordMap f (prefixWord ξ n) '' (K : Set X) :=
      hΨξ ▸ codingMap_mem_prefixWord_image hc hnorm hφ hf hK ξ n
    obtain ⟨z, hzK, rfl⟩ := hx_mem
    have hzv₀ : c z v₀ ≤ M := by
      have h1 := ofReal_le_semimetricDiam (c := c) (H := (K : Set X) ∪ {v₀})
        (Or.inl hzK) (Or.inr (mem_singleton v₀))
      rw [← ENNReal.ofReal_toReal hdiam_lt.ne] at h1
      exact (ENNReal.ofReal_le_ofReal_iff hM_nonneg).mp h1
    rw [hc.isSemimetric.comm]
    have hcontr := wordMap_contraction hc.isSemimetric hφ hf (prefixWord ξ n) z v₀
    rw [prefixWord_length] at hcontr
    exact hcontr.trans (hψ.monotoneOn_iterate n (hc.isSemimetric.nonneg z v₀) hM_nonneg hzv₀)

/-- Specialization of `attractor_subset_closure_openSet` to a contracting similitude system. -/
theorem attractor_subset_closure_of_similitude {c : X → X → ℝ} (hc : IsRegularSemimetric c)
    (hnorm : IsNormalSemimetric c) {ℓ : ℕ} [NeZero ℓ]
    {f : Fin ℓ → X → X} {r : Fin ℓ → ℝ}
    (hsim : IsContractingSimilitudeSystem c f r)
    {K : @NonemptyCompacts X (semimetricTopology c)}
    (hK : (K : Set X) = ⋃ j : Fin ℓ, f j '' (K : Set X))
    {V : Set X} (hV_ne : V.Nonempty) (hV_inv : (⋃ j : Fin ℓ, f j '' V) ⊆ V) :
    (K : Set X) ⊆ @closure X (semimetricTopology c) V :=
  attractor_subset_closure_openSet hc hnorm
    (fun j ↦ hsim.isRightContinuousComparisonFunction j)
    (fun j ↦ hsim.isSemimetricPhiContraction j) hK hV_ne hV_inv

end SimilitudesAndOpenSet

/-! ### Finite-word products, ball surjectivity, and homeomorphism properties -/

section WordProductsAndBalls

variable {X : Type*}

/-- Finite-word product $r_\sigma = r_{\sigma_1} \cdots r_{\sigma_m}$ with $r_{[]} = 1$. -/
def wordProd {ℓ : ℕ} (r : Fin ℓ → ℝ) (σ : List (Fin ℓ)) : ℝ :=
  (σ.map r).prod

/-- Equational unfolding of `wordProd`. -/
theorem wordProd_def {ℓ : ℕ} (r : Fin ℓ → ℝ) (σ : List (Fin ℓ)) :
    wordProd r σ = (σ.map r).prod := by rfl

/-- Empty-word product equals $1$. -/
@[simp]
theorem wordProd_nil {ℓ : ℕ} (r : Fin ℓ → ℝ) : wordProd r [] = 1 := by rfl

/-- Prepending symbol `j` multiplies `wordProd r σ` on the left by `r j`. -/
@[simp]
theorem wordProd_cons {ℓ : ℕ} (r : Fin ℓ → ℝ) (j : Fin ℓ) (σ : List (Fin ℓ)) :
    wordProd r (j :: σ) = r j * wordProd r σ := by rfl

/-- Single-symbol word product equals `r j`. -/
theorem wordProd_singleton {ℓ : ℕ} (r : Fin ℓ → ℝ) (j : Fin ℓ) :
    wordProd r [j] = r j := by simp

/-- Word product over a concatenated word factors as a product. -/
theorem wordProd_append {ℓ : ℕ} (r : Fin ℓ → ℝ) (σ₁ σ₂ : List (Fin ℓ)) :
    wordProd r (σ₁ ++ σ₂) = wordProd r σ₁ * wordProd r σ₂ := by
  simp [wordProd_def]

/-- Positivity of `wordProd r σ` when all weights are positive. -/
theorem wordProd_pos {ℓ : ℕ} {r : Fin ℓ → ℝ} (hr : ∀ j, 0 < r j) (σ : List (Fin ℓ)) :
    0 < wordProd r σ := by
  induction σ with
  | nil => simp
  | cons j σ ih => exact mul_pos (hr j) ih

/-- Nonnegativity of `wordProd r σ` when all weights are nonnegative. -/
theorem wordProd_nonneg {ℓ : ℕ} {r : Fin ℓ → ℝ} (hr : ∀ j, 0 ≤ r j) (σ : List (Fin ℓ)) :
    0 ≤ wordProd r σ := by
  induction σ with
  | nil => simp
  | cons j σ ih => exact mul_nonneg (hr j) ih

/-- Upper bound `wordProd r σ ≤ 1` when $0 \le r_j \le 1$. -/
theorem wordProd_le_one {ℓ : ℕ} {r : Fin ℓ → ℝ} (hr0 : ∀ j, 0 ≤ r j) (hr1 : ∀ j, r j ≤ 1)
    (σ : List (Fin ℓ)) : wordProd r σ ≤ 1 := by
  induction σ with
  | nil => simp
  | cons j σ ih =>
    exact (mul_le_mul (hr1 j) ih (wordProd_nonneg hr0 σ) zero_le_one).trans_eq (one_mul 1)

/-- Upper bound $r_\sigma \le r_{\max}^{|\sigma|}$. -/
theorem wordProd_le_pow_maxRatio {ℓ : ℕ} [NeZero ℓ] {r : Fin ℓ → ℝ} (hr0 : ∀ j, 0 ≤ r j)
    (σ : List (Fin ℓ)) : wordProd r σ ≤ maxRatio r ^ σ.length := by
  induction σ with
  | nil => simp
  | cons j σ ih =>
    simp only [wordProd_cons, List.length_cons, pow_succ']
    exact mul_le_mul (le_maxRatio r j) ih (wordProd_nonneg hr0 σ)
      ((hr0 j).trans (le_maxRatio r j))

/-- Lower bound $r_{\min}^{|\sigma|} \le r_\sigma$. -/
theorem pow_minRatio_le_wordProd {ℓ : ℕ} [NeZero ℓ] {r : Fin ℓ → ℝ} (hr0 : ∀ j, 0 ≤ r j)
    (σ : List (Fin ℓ)) : minRatio r ^ σ.length ≤ wordProd r σ := by
  have hmin0 : 0 ≤ minRatio r :=
    (Finset.le_inf'_iff Finset.univ_nonempty r).mpr fun j _ ↦ hr0 j
  induction σ with
  | nil => simp
  | cons j σ ih =>
    simp only [wordProd_cons, List.length_cons, pow_succ']
    exact mul_le_mul (minRatio_le r j) ih (pow_nonneg hmin0 _) (hr0 j)

/-- Compatibility of `wordProd` with real powers: $(r^\alpha)_\sigma = (r_\sigma)^\alpha$ when
$r_j > 0$. -/
theorem wordProd_rpow {ℓ : ℕ} {r : Fin ℓ → ℝ} (hr : ∀ j, 0 < r j) (α : ℝ)
    (σ : List (Fin ℓ)) : wordProd (fun j ↦ r j ^ α) σ = wordProd r σ ^ α := by
  induction σ with
  | nil => simp
  | cons j σ ih =>
    simp only [wordProd_cons, ih]
    exact (Real.mul_rpow (hr j).le (wordProd_pos hr σ).le).symm

/-- Decomposition $r_\sigma = r_{\sigma.\mathrm{dropLast}} \cdot r_{\sigma.\mathrm{getLast}}$ for
a nonempty word $\sigma$. -/
theorem wordProd_dropLast_mul_getLast {ℓ : ℕ} (r : Fin ℓ → ℝ) {σ : List (Fin ℓ)}
    (hσ : σ ≠ []) : wordProd r σ = wordProd r σ.dropLast * r (σ.getLast hσ) := by
  conv_lhs => rw [← List.dropLast_append_getLast hσ]
  rw [wordProd_append, wordProd_singleton]

/-- Distance scaling $c(f_\sigma(x), f_\sigma(y)) = r_\sigma c(x, y)$ along any finite word. -/
theorem wordMap_similitude {c : X → X → ℝ} {ℓ : ℕ} {f : Fin ℓ → X → X} {r : Fin ℓ → ℝ}
    (hsim : IsContractingSimilitudeSystem c f r) (σ : List (Fin ℓ)) (x y : X) :
    c (wordMap f σ x) (wordMap f σ y) = wordProd r σ * c x y := by
  induction σ with
  | nil => simp
  | cons j σ ih =>
    simp only [wordMap_cons, Function.comp_apply, hsim.similitude j, ih, wordProd_cons, mul_assoc]

/-- Diameter scaling $\mathrm{diam}(f_\sigma(B)) = r_\sigma \mathrm{diam}(B)$ for any subset
$B \subseteq X$. -/
theorem semimetricDiam_wordMap_of_similitude {c : X → X → ℝ} {ℓ : ℕ} {f : Fin ℓ → X → X}
    {r : Fin ℓ → ℝ} (hsim : IsContractingSimilitudeSystem c f r) (σ : List (Fin ℓ)) (B : Set X) :
    semimetricDiam c (wordMap f σ '' B) = ENNReal.ofReal (wordProd r σ) * semimetricDiam c B :=
  semimetricDiam_image_of_similitude (wordProd_pos hsim.ratio_pos σ) (wordMap_similitude hsim σ) B

/-- Surjectivity of `wordMap f σ` when each `f j` is surjective. -/
theorem wordMap_surjective {ℓ : ℕ} {f : Fin ℓ → X → X}
    (hsurj : ∀ j, Function.Surjective (f j)) (σ : List (Fin ℓ)) :
    Function.Surjective (wordMap f σ) := by
  induction σ with
  | nil => rw [wordMap_nil]; exact Function.surjective_id
  | cons j σ ih => rw [wordMap_cons]; exact (hsurj j).comp ih

/-- Injectivity of `wordMap f σ` when each `f j` is injective. -/
theorem wordMap_injective {ℓ : ℕ} {f : Fin ℓ → X → X}
    (hinj : ∀ j, Function.Injective (f j)) (σ : List (Fin ℓ)) :
    Function.Injective (wordMap f σ) := by
  induction σ with
  | nil => rw [wordMap_nil]; exact Function.injective_id
  | cons j σ ih => rw [wordMap_cons]; exact (hinj j).comp ih

/-- Bijectivity of `wordMap f σ` for a contracting similitude system on a semimetric space. -/
theorem wordMap_bijective {c : X → X → ℝ} (hc : IsSemimetric c) {ℓ : ℕ} {f : Fin ℓ → X → X}
    {r : Fin ℓ → ℝ} (hsim : IsContractingSimilitudeSystem c f r) (σ : List (Fin ℓ)) :
    Function.Bijective (wordMap f σ) :=
  ⟨wordMap_injective (hsim.injective hc) σ, wordMap_surjective hsim.surjective σ⟩

/-- Exact ball equivariance $B_c(f_\sigma(x), \delta r_\sigma) = f_\sigma(B_c(x, \delta))$ for a
contracting surjective similitude system. -/
theorem semimetricBall_wordMap_eq {c : X → X → ℝ} {ℓ : ℕ} {f : Fin ℓ → X → X} {r : Fin ℓ → ℝ}
    (hsim : IsContractingSimilitudeSystem c f r) (σ : List (Fin ℓ)) (δ : ℝ) (x : X) :
    semimetricBall c (wordMap f σ x) (δ * wordProd r σ) =
      wordMap f σ '' semimetricBall c x δ := by
  have hrσ : 0 < wordProd r σ := wordProd_pos hsim.ratio_pos σ
  ext y
  constructor
  · intro hy
    obtain ⟨z, rfl⟩ := wordMap_surjective hsim.surjective σ y
    rw [mem_semimetricBall_iff, wordMap_similitude hsim σ x z, mul_comm δ] at hy
    exact ⟨z, lt_of_mul_lt_mul_left hy hrσ.le, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    rw [mem_semimetricBall_iff] at hz ⊢
    rw [wordMap_similitude hsim σ x z, mul_comm δ]
    exact mul_lt_mul_of_pos_left hz hrσ

/-- Every finite-word map $f_\sigma$ of a contracting surjective similitude system on a regular
semimetric space is an open map. -/
theorem wordMap_isOpenMap {c : X → X → ℝ} (hc : IsRegularSemimetric c) {ℓ : ℕ}
    {f : Fin ℓ → X → X} {r : Fin ℓ → ℝ} (hsim : IsContractingSimilitudeSystem c f r)
    (σ : List (Fin ℓ)) :
    @IsOpenMap X X (semimetricTopology c) (semimetricTopology c) (wordMap f σ) := by
  let _ : TopologicalSpace X := semimetricTopology c
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hxU, rfl⟩
  obtain ⟨δ, hδ, hball⟩ := (mem_nhds_semimetricTopology_iff hc).mp (hU.mem_nhds hxU)
  refine (mem_nhds_semimetricTopology_iff hc).mpr
    ⟨δ * wordProd r σ, mul_pos hδ (wordProd_pos hsim.ratio_pos σ), ?_⟩
  change semimetricBall c (wordMap f σ x) (δ * wordProd r σ) ⊆ wordMap f σ '' U
  rw [semimetricBall_wordMap_eq hsim σ δ x]
  exact image_mono hball

/-- Homeomorphism $f_\sigma : X \simeq_t X$ induced by `wordMap f σ` on $(X, \sigma_c)$ for a
contracting surjective similitude system on a regular semimetric space. -/
noncomputable def wordMap_homeomorph {c : X → X → ℝ} (hc : IsRegularSemimetric c) {ℓ : ℕ}
    {f : Fin ℓ → X → X} {r : Fin ℓ → ℝ} (hsim : IsContractingSimilitudeSystem c f r)
    (σ : List (Fin ℓ)) :
    @Homeomorph X X (semimetricTopology c) (semimetricTopology c) :=
  let _ : TopologicalSpace X := semimetricTopology c
  (Equiv.ofBijective (wordMap f σ)
    (wordMap_bijective hc.isSemimetric hsim σ)).toHomeomorphOfContinuousOpen
    (wordMap_continuous hc (fun j ↦ hsim.isSemimetricPhiContraction j) σ)
    (wordMap_isOpenMap hc hsim σ)

/-- Pointwise evaluation of `wordMap_homeomorph`. -/
@[simp]
theorem wordMap_homeomorph_apply {c : X → X → ℝ} (hc : IsRegularSemimetric c) {ℓ : ℕ}
    {f : Fin ℓ → X → X} {r : Fin ℓ → ℝ} (hsim : IsContractingSimilitudeSystem c f r)
    (σ : List (Fin ℓ)) (x : X) :
    wordMap_homeomorph hc hsim σ x = wordMap f σ x := by rfl

/-- Coercion of `wordMap_homeomorph` to a function equals `wordMap f σ`. -/
theorem coe_wordMap_homeomorph {c : X → X → ℝ} (hc : IsRegularSemimetric c) {ℓ : ℕ}
    {f : Fin ℓ → X → X} {r : Fin ℓ → ℝ} (hsim : IsContractingSimilitudeSystem c f r)
    (σ : List (Fin ℓ)) :
    ⇑(wordMap_homeomorph hc hsim σ) = wordMap f σ := by rfl

/-- Each generator $f_j$ of a contracting surjective similitude system on a regular semimetric
space is an open map. -/
theorem similitude_isOpenMap {c : X → X → ℝ} (hc : IsRegularSemimetric c) {ℓ : ℕ}
    {f : Fin ℓ → X → X} {r : Fin ℓ → ℝ} (hsim : IsContractingSimilitudeSystem c f r)
    (j : Fin ℓ) :
    @IsOpenMap X X (semimetricTopology c) (semimetricTopology c) (f j) := by
  rw [← wordMap_singleton f j]
  exact wordMap_isOpenMap hc hsim [j]

/-- Each generator $f_j$ of a contracting surjective similitude system on a regular semimetric
space is a homeomorphism of $(X, \sigma_c)$ onto itself. -/
noncomputable def similitude_homeomorph {c : X → X → ℝ} (hc : IsRegularSemimetric c) {ℓ : ℕ}
    {f : Fin ℓ → X → X} {r : Fin ℓ → ℝ} (hsim : IsContractingSimilitudeSystem c f r)
    (j : Fin ℓ) :
    @Homeomorph X X (semimetricTopology c) (semimetricTopology c) :=
  wordMap_homeomorph hc hsim [j]

/-- Pointwise evaluation of `similitude_homeomorph`. -/
@[simp]
theorem similitude_homeomorph_apply {c : X → X → ℝ} (hc : IsRegularSemimetric c) {ℓ : ℕ}
    {f : Fin ℓ → X → X} {r : Fin ℓ → ℝ} (hsim : IsContractingSimilitudeSystem c f r)
    (j : Fin ℓ) (x : X) :
    similitude_homeomorph hc hsim j x = f j x := by
  change wordMap_homeomorph hc hsim [j] x = f j x
  rw [wordMap_homeomorph_apply, wordMap_singleton]

end WordProductsAndBalls

/-! ### Prefix incomparability, minimal cut-sets, and scale cut-sets -/

section CutSets

variable {X : Type*}

/-- Two finite words $\sigma, \tau$ are *incomparable* if neither is a prefix of the other. -/
def WordsIncomparable {α : Type*} (σ τ : List α) : Prop :=
  ¬ (σ <+: τ) ∧ ¬ (τ <+: σ)

/-- Equational unfolding of `WordsIncomparable`. -/
theorem wordsIncomparable_def {α : Type*} (σ τ : List α) :
    WordsIncomparable σ τ = (¬ (σ <+: τ) ∧ ¬ (τ <+: σ)) := by rfl

/-- Logical characterization of `WordsIncomparable`. -/
@[simp]
theorem wordsIncomparable_iff {α : Type*} {σ τ : List α} :
    WordsIncomparable σ τ ↔ ¬ (σ <+: τ) ∧ ¬ (τ <+: σ) := by rfl

/-- Symmetry of `WordsIncomparable`. -/
theorem WordsIncomparable.symm {α : Type*} {σ τ : List α} (h : WordsIncomparable σ τ) :
    WordsIncomparable τ σ :=
  ⟨h.2, h.1⟩

/-- Incomparable words are distinct. -/
theorem WordsIncomparable.ne {α : Type*} {σ τ : List α} (h : WordsIncomparable σ τ) :
    σ ≠ τ :=
  fun heq ↦ h.1 (heq ▸ List.prefix_refl σ)

/-- Longest-common-prefix decomposition of two incomparable words: there exist a common prefix
$w$ and distinct symbols $i \ne j$ such that $w ++ [i] <+: \sigma$ and $w ++ [j] <+: \tau$. -/
theorem exists_common_prefix_of_wordsIncomparable {α : Type*} {σ τ : List α}
    (h : WordsIncomparable σ τ) :
    ∃ (w : List α) (i j : α), i ≠ j ∧ (w ++ [i]) <+: σ ∧ (w ++ [j]) <+: τ := by
  classical
  induction σ generalizing τ with
  | nil => exact absurd List.nil_prefix h.1
  | cons a σ' ih =>
    cases τ with
    | nil => exact absurd List.nil_prefix h.2
    | cons b τ' =>
      by_cases hab : a = b
      · subst hab
        have h' : WordsIncomparable σ' τ' := by
          rw [wordsIncomparable_iff] at h ⊢
          simpa using h
        obtain ⟨w, i, j, hij, hσ', hτ'⟩ := ih h'
        exact ⟨a :: w, i, j, hij, by simpa using hσ', by simpa using hτ'⟩
      · exact ⟨[], a, b, hab, ⟨σ', rfl⟩, ⟨τ', rfl⟩⟩

/-- Finite word $\sigma$ is a prefix of the infinite symbol sequence $\xi : \mathbb{N} \to
\mathrm{Fin}\,\ell$ if $\xi|_{|\sigma|} = \sigma$. -/
def IsWordPrefixOfSeq {ℓ : ℕ} (σ : List (Fin ℓ)) (ξ : ℕ → Fin ℓ) : Prop :=
  prefixWord ξ σ.length = σ

/-- Equational unfolding of `IsWordPrefixOfSeq`. -/
theorem isWordPrefixOfSeq_def {ℓ : ℕ} (σ : List (Fin ℓ)) (ξ : ℕ → Fin ℓ) :
    IsWordPrefixOfSeq σ ξ = (prefixWord ξ σ.length = σ) := by rfl

/-- Logical characterization of `IsWordPrefixOfSeq`. -/
@[simp]
theorem isWordPrefixOfSeq_iff {ℓ : ℕ} {σ : List (Fin ℓ)} {ξ : ℕ → Fin ℓ} :
    IsWordPrefixOfSeq σ ξ ↔ prefixWord ξ σ.length = σ := by rfl

/-- The empty word is a prefix of every infinite sequence. -/
theorem isWordPrefixOfSeq_nil {ℓ : ℕ} (ξ : ℕ → Fin ℓ) : IsWordPrefixOfSeq [] ξ := by
  simp

/-- Head-tail decomposition of `IsWordPrefixOfSeq` on `j :: σ`. -/
theorem isWordPrefixOfSeq_cons {ℓ : ℕ} {j : Fin ℓ} {σ : List (Fin ℓ)} {ξ : ℕ → Fin ℓ} :
    IsWordPrefixOfSeq (j :: σ) ξ ↔ ξ 0 = j ∧ IsWordPrefixOfSeq σ (fun i ↦ ξ (i + 1)) := by
  rw [isWordPrefixOfSeq_iff, isWordPrefixOfSeq_iff, List.length_cons, prefixWord_succ_cons,
    List.cons.injEq]

/-- Coordinatewise characterization of `IsWordPrefixOfSeq`. -/
theorem isWordPrefixOfSeq_iff_forall {ℓ : ℕ} {σ : List (Fin ℓ)} {ξ : ℕ → Fin ℓ} :
    IsWordPrefixOfSeq σ ξ ↔ ∀ k : Fin σ.length, ξ k = σ.get k := by
  rw [isWordPrefixOfSeq_iff, prefixWord_def, List.ext_getElem_iff]
  simp [Fin.forall_iff]

/-- For every $n \in \mathbb{N}$, `prefixWord ξ n` is a prefix of `ξ`. -/
theorem isWordPrefixOfSeq_prefixWord {ℓ : ℕ} (ξ : ℕ → Fin ℓ) (n : ℕ) :
    IsWordPrefixOfSeq (prefixWord ξ n) ξ := by simp

/-- Monotonicity of `prefixWord ξ` under `List.IsPrefix`. -/
theorem prefixWord_isPrefix_of_le {ℓ : ℕ} (ξ : ℕ → Fin ℓ) {m n : ℕ} (hmn : m ≤ n) :
    prefixWord ξ m <+: prefixWord ξ n := by
  induction hmn with
  | refl => exact List.prefix_refl _
  | step _ ih => rw [prefixWord_succ]; exact ih.trans (List.prefix_append _ _)

/-- Two finite prefixes of the same infinite sequence are comparable under `List.IsPrefix`. -/
theorem prefix_or_prefix_of_isWordPrefixOfSeq {ℓ : ℕ} {σ τ : List (Fin ℓ)} {ξ : ℕ → Fin ℓ}
    (hσ : IsWordPrefixOfSeq σ ξ) (hτ : IsWordPrefixOfSeq τ ξ) :
    σ <+: τ ∨ τ <+: σ := by
  rw [isWordPrefixOfSeq_iff] at hσ hτ
  rcases le_total σ.length τ.length with hle | hle
  · left; rw [← hσ, ← hτ]; exact prefixWord_isPrefix_of_le ξ hle
  · right; rw [← hσ, ← hτ]; exact prefixWord_isPrefix_of_le ξ hle

/-- Every cylinder $\{ \xi \mid \sigma \text{ is a prefix of } \xi \}$ is open in the product
topology on $\mathbb{N} \to \mathrm{Fin}\,\ell$. -/
theorem isOpen_cylinder_isWordPrefixOfSeq {ℓ : ℕ} (σ : List (Fin ℓ)) :
    IsOpen {ξ : ℕ → Fin ℓ | IsWordPrefixOfSeq σ ξ} := by
  have hEq : {ξ : ℕ → Fin ℓ | IsWordPrefixOfSeq σ ξ} =
      ⋂ k : Fin σ.length, (fun ξ : ℕ → Fin ℓ ↦ ξ k) ⁻¹' {σ.get k} := by
    ext ξ
    rw [mem_ofPred_eq, isWordPrefixOfSeq_iff_forall]
    simp
  rw [hEq]
  exact isOpen_iInter_of_finite fun k ↦ (isOpen_discrete _).preimage (continuous_apply (k : ℕ))

/-- Every cylinder $\{ \xi \mid \sigma \text{ is a prefix of } \xi \}$ is Borel measurable. -/
theorem measurableSet_cylinder_isWordPrefixOfSeq {ℓ : ℕ} (σ : List (Fin ℓ)) :
    MeasurableSet {ξ : ℕ → Fin ℓ | IsWordPrefixOfSeq σ ξ} :=
  (isOpen_cylinder_isWordPrefixOfSeq σ).measurableSet

/-- A subset $P \subseteq \{1, \dots, \ell\}^*$ is a *cut-set* if every infinite sequence
$\xi \in \{1, \dots, \ell\}^{\mathbb{N}}$ has a prefix in $P$. -/
def IsCutSet {ℓ : ℕ} (P : Set (List (Fin ℓ))) : Prop :=
  ∀ ξ : ℕ → Fin ℓ, ∃ σ ∈ P, IsWordPrefixOfSeq σ ξ

/-- Equational unfolding of `IsCutSet`. -/
theorem isCutSet_def {ℓ : ℕ} (P : Set (List (Fin ℓ))) :
    IsCutSet P = (∀ ξ : ℕ → Fin ℓ, ∃ σ ∈ P, IsWordPrefixOfSeq σ ξ) := by rfl

/-- Logical characterization of `IsCutSet`. -/
@[simp]
theorem isCutSet_iff {ℓ : ℕ} {P : Set (List (Fin ℓ))} :
    IsCutSet P ↔ ∀ ξ : ℕ → Fin ℓ, ∃ σ ∈ P, IsWordPrefixOfSeq σ ξ := by rfl

/-- A cut-set $P$ is *minimal* if no element of $P$ is a proper prefix of another element of
$P$. -/
def IsMinimalCutSet {ℓ : ℕ} (P : Set (List (Fin ℓ))) : Prop :=
  IsCutSet P ∧ ∀ σ ∈ P, ∀ τ ∈ P, σ <+: τ → σ = τ

/-- Equational unfolding of `IsMinimalCutSet`. -/
theorem isMinimalCutSet_def {ℓ : ℕ} (P : Set (List (Fin ℓ))) :
    IsMinimalCutSet P = (IsCutSet P ∧ ∀ σ ∈ P, ∀ τ ∈ P, σ <+: τ → σ = τ) := by rfl

/-- Logical characterization of `IsMinimalCutSet`. -/
@[simp]
theorem isMinimalCutSet_iff {ℓ : ℕ} {P : Set (List (Fin ℓ))} :
    IsMinimalCutSet P ↔ IsCutSet P ∧ ∀ σ ∈ P, ∀ τ ∈ P, σ <+: τ → σ = τ := by rfl

/-- Distinct words in a minimal cut-set are incomparable. -/
theorem IsMinimalCutSet.wordsIncomparable {ℓ : ℕ} {P : Set (List (Fin ℓ))}
    (hP : IsMinimalCutSet P) {σ τ : List (Fin ℓ)} (hσ : σ ∈ P) (hτ : τ ∈ P) (hne : σ ≠ τ) :
    WordsIncomparable σ τ :=
  ⟨fun h ↦ hne (hP.2 σ hσ τ hτ h), fun h ↦ hne (hP.2 τ hτ σ hσ h).symm⟩

/-- Every infinite sequence $\xi$ admits a unique prefix in a minimal cut-set $P$. -/
theorem IsMinimalCutSet.existsUnique {ℓ : ℕ} {P : Set (List (Fin ℓ))}
    (hP : IsMinimalCutSet P) (ξ : ℕ → Fin ℓ) :
    ∃! σ, σ ∈ P ∧ IsWordPrefixOfSeq σ ξ := by
  obtain ⟨σ, hσP, hσξ⟩ := hP.1 ξ
  refine ⟨σ, ⟨hσP, hσξ⟩, fun τ ⟨hτP, hτξ⟩ ↦ ?_⟩
  rcases prefix_or_prefix_of_isWordPrefixOfSeq hσξ hτξ with h | h
  · exact (hP.2 σ hσP τ hτP h).symm
  · exact hP.2 τ hτP σ hσP h

/-- Every minimal cut-set on a nonempty finite alphabet `Fin ℓ` is finite, by compactness of the
symbolic space $\mathbb{N} \to \mathrm{Fin}\,\ell$. -/
theorem IsMinimalCutSet.finite {ℓ : ℕ} [NeZero ℓ] {P : Set (List (Fin ℓ))}
    (hP : IsMinimalCutSet P) : P.Finite := by
  have hcov : (univ : Set (ℕ → Fin ℓ)) ⊆
      ⋃ σ ∈ P, {ξ : ℕ → Fin ℓ | IsWordPrefixOfSeq σ ξ} := by
    intro ξ _
    obtain ⟨σ, hσP, hσξ⟩ := hP.1 ξ
    exact mem_iUnion₂.mpr ⟨σ, hσP, hσξ⟩
  obtain ⟨F, hFP, hF_fin, hF_cov⟩ := isCompact_univ.elim_finite_subcover_image
    (fun σ _ ↦ isOpen_cylinder_isWordPrefixOfSeq σ) hcov
  refine hF_fin.subset fun τ hτP ↦ ?_
  let ξ : ℕ → Fin ℓ := fun k ↦ if hk : k < τ.length then τ.get ⟨k, hk⟩ else 0
  have hτξ : IsWordPrefixOfSeq τ ξ :=
    isWordPrefixOfSeq_iff_forall.mpr fun ⟨k, hk⟩ ↦ by simp [ξ, hk]
  obtain ⟨σ, hσF, hσξ⟩ := mem_iUnion₂.mp (hF_cov (mem_univ ξ))
  have hEq : τ = σ := (hP.existsUnique ξ).unique ⟨hτP, hτξ⟩ ⟨hFP hσF, hσξ⟩
  exact hEq ▸ hσF

/-- Iterated shift equivariance $\Psi(\xi) = f_{\xi|_n}(\Psi(\xi_{\cdot + n}))$ of the coding map.
-/
theorem codingMap_word_shift {c : X → X → ℝ} (hc : IsRegularSemimetric c)
    (hnorm : IsNormalSemimetric c) {ℓ : ℕ} [NeZero ℓ]
    {f : Fin ℓ → X → X} {φ : Fin ℓ → ℝ → ℝ}
    (hφ : ∀ j, IsRightContinuousComparisonFunction (φ j))
    (hf : ∀ j, IsSemimetricPhiContraction c (φ j) (f j))
    {K : @NonemptyCompacts X (semimetricTopology c)}
    (hK : (K : Set X) = ⋃ j : Fin ℓ, f j '' (K : Set X))
    (ξ : ℕ → Fin ℓ) (n : ℕ) :
    (codingMap hc hnorm hφ hf hK ξ : X) =
      wordMap f (prefixWord ξ n) (codingMap hc hnorm hφ hf hK (fun i ↦ ξ (i + n)) : X) := by
  induction n generalizing ξ with
  | zero => simp
  | succ n ih =>
    rw [prefixWord_succ_cons, wordMap_cons, Function.comp_apply,
      codingMap_shift hc hnorm hφ hf hK ξ, ih (fun i ↦ ξ (i + 1))]
    rfl

/-- Shift equivariance $\Psi(\xi) = f_\sigma(\Psi(\xi_{\cdot + |\sigma|}))$ whenever $\sigma$ is a
prefix of $\xi$. -/
theorem codingMap_of_isWordPrefixOfSeq {c : X → X → ℝ} (hc : IsRegularSemimetric c)
    (hnorm : IsNormalSemimetric c) {ℓ : ℕ} [NeZero ℓ]
    {f : Fin ℓ → X → X} {φ : Fin ℓ → ℝ → ℝ}
    (hφ : ∀ j, IsRightContinuousComparisonFunction (φ j))
    (hf : ∀ j, IsSemimetricPhiContraction c (φ j) (f j))
    {K : @NonemptyCompacts X (semimetricTopology c)}
    (hK : (K : Set X) = ⋃ j : Fin ℓ, f j '' (K : Set X))
    {σ : List (Fin ℓ)} {ξ : ℕ → Fin ℓ} (hσ : IsWordPrefixOfSeq σ ξ) :
    (codingMap hc hnorm hφ hf hK ξ : X) =
      wordMap f σ (codingMap hc hnorm hφ hf hK (fun i ↦ ξ (i + σ.length)) : X) := by
  have h1 := codingMap_word_shift hc hnorm hφ hf hK ξ σ.length
  rwa [isWordPrefixOfSeq_iff.mp hσ] at h1

/-- Cylinder factorization of `symbolProductMeasure` along a finite word $\sigma$ and the shifted
tail $\xi_{\cdot + |\sigma|}$. -/
theorem symbolProductMeasure_word_shift {ℓ : ℕ} (p : Fin ℓ → ℝ) (hp_pos : ∀ j, 0 < p j)
    (hp_sum : ∑ j : Fin ℓ, p j = 1) (σ : List (Fin ℓ)) {E : Set (ℕ → Fin ℓ)}
    (hE : MeasurableSet E) :
    symbolProductMeasure p {ξ | IsWordPrefixOfSeq σ ξ ∧ (fun i ↦ ξ (i + σ.length)) ∈ E} =
      ENNReal.ofReal (wordProd p σ) * symbolProductMeasure p E := by
  induction σ generalizing E with
  | nil =>
    simp only [isWordPrefixOfSeq_nil, List.length_nil, add_zero, true_and, wordProd_nil,
      ENNReal.ofReal_one, one_mul]
    rfl
  | cons j σ ih =>
    let E' : Set (ℕ → Fin ℓ) := {η | IsWordPrefixOfSeq σ η ∧ (fun i ↦ η (i + σ.length)) ∈ E}
    have hshift_meas : Measurable (fun η : ℕ → Fin ℓ ↦ fun i ↦ η (i + σ.length)) :=
      Measurable.of_eval fun i ↦ measurable_pi_apply (i + σ.length)
    have hE'_meas : MeasurableSet E' :=
      (measurableSet_cylinder_isWordPrefixOfSeq σ).inter (hE.preimage hshift_meas)
    have hset : {ξ | IsWordPrefixOfSeq (j :: σ) ξ ∧ (fun i ↦ ξ (i + (j :: σ).length)) ∈ E} =
        {ξ | ξ 0 = j ∧ (fun i ↦ ξ (i + 1)) ∈ E'} := by
      ext ξ
      simp only [mem_ofPred_eq, isWordPrefixOfSeq_cons, List.length_cons, E', and_assoc]
      rfl
    rw [hset, symbolProductMeasure_head_shift p hp_pos hp_sum j hE'_meas, ih hE, ← mul_assoc,
      ← ENNReal.ofReal_mul (hp_pos j).le, wordProd_cons]

/-- Evaluation of the invariant measure $\mu_{\mathbf{p}}$ along any finite minimal cut-set $P$:
$\mu_{\mathbf{p}}(A) = \sum_{\sigma \in P} p_\sigma \mu_{\mathbf{p}}(f_\sigma^{-1}(A))$ for every
Borel measurable set $A \subseteq X$. -/
theorem invariantMeasure_minimalCutSet_apply {c : X → X → ℝ} (hc : IsRegularSemimetric c)
    (hnorm : IsNormalSemimetric c) {ℓ : ℕ} [NeZero ℓ]
    {f : Fin ℓ → X → X} {φ : Fin ℓ → ℝ → ℝ}
    (hφ : ∀ j, IsRightContinuousComparisonFunction (φ j))
    (hf : ∀ j, IsSemimetricPhiContraction c (φ j) (f j))
    {K : @NonemptyCompacts X (semimetricTopology c)}
    (hK : (K : Set X) = ⋃ j : Fin ℓ, f j '' (K : Set X))
    (p : Fin ℓ → ℝ) (hp_pos : ∀ j, 0 < p j) (hp_sum : ∑ j : Fin ℓ, p j = 1)
    {P : Finset (List (Fin ℓ))} (hP : IsMinimalCutSet (P : Set (List (Fin ℓ))))
    {A : Set X} (hA : @MeasurableSet X (@borel X (semimetricTopology c)) A) :
    invariantMeasure hc hnorm hφ hf hK p A =
      ∑ σ ∈ P, ENNReal.ofReal (wordProd p σ) *
        invariantMeasure hc hnorm hφ hf hK p (wordMap f σ ⁻¹' A) := by
  let _ : TopologicalSpace X := semimetricTopology c
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  let Ψ := codingMap hc hnorm hφ hf hK
  have hΨ_cont : Continuous Ψ := (codingMap_continuous_and_surjective hc hnorm hφ hf hK).1
  have hemb_meas : Measurable (Subtype.val ∘ Ψ) :=
    (continuous_subtype_val.comp hΨ_cont).measurable
  rw [invariantMeasure_apply hc hnorm hφ hf hK p hA]
  let C : List (Fin ℓ) → Set (ℕ → Fin ℓ) := fun σ ↦
    {ξ | IsWordPrefixOfSeq σ ξ} ∩ (Subtype.val ∘ Ψ) ⁻¹' A
  have hpart : (Subtype.val ∘ Ψ) ⁻¹' A = ⋃ σ ∈ P, C σ := by
    ext ξ
    simp only [mem_preimage, mem_iUnion, C, mem_inter_iff, mem_ofPred_eq]
    refine ⟨fun hξ ↦ ?_, fun ⟨_, _, _, hξ⟩ ↦ hξ⟩
    obtain ⟨σ, hσP, hσξ⟩ := hP.1 ξ
    exact ⟨σ, hσP, hσξ, hξ⟩
  have hdisj : (P : Set (List (Fin ℓ))).PairwiseDisjoint C := by
    intro σ hσ τ hτ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ξ ⟨hσξ, _⟩ ⟨hτξ, _⟩
    exact hne ((hP.existsUnique ξ).unique ⟨hσ, hσξ⟩ ⟨hτ, hτξ⟩)
  have hmeasC : ∀ σ ∈ P, MeasurableSet (C σ) := fun σ _ ↦
    (measurableSet_cylinder_isWordPrefixOfSeq σ).inter (hemb_meas hA)
  rw [hpart, measure_biUnion_finset hdisj hmeasC]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hfσ_meas : Measurable (wordMap f σ) := (wordMap_continuous hc hf σ).measurable
  rw [invariantMeasure_apply hc hnorm hφ hf hK p (hfσ_meas hA)]
  have hset : C σ = {ξ | IsWordPrefixOfSeq σ ξ ∧
      (fun i ↦ ξ (i + σ.length)) ∈ (Subtype.val ∘ Ψ) ⁻¹' (wordMap f σ ⁻¹' A)} := by
    ext ξ
    simp only [C, mem_inter_iff, mem_ofPred_eq, mem_preimage, Function.comp_apply]
    refine and_congr_right fun hσξ ↦ ?_
    rw [codingMap_of_isWordPrefixOfSeq hc hnorm hφ hf hK hσξ]
  rw [hset]
  exact symbolProductMeasure_word_shift p hp_pos hp_sum σ (hemb_meas (hfσ_meas hA))

/-- Measure-level minimal cut-set identity
$\mu_{\mathbf{p}} = \sum_{\sigma \in P} p_\sigma \mu_{\mathbf{p}} \circ f_\sigma^{-1}$. -/
theorem invariantMeasure_minimalCutSet {c : X → X → ℝ} (hc : IsRegularSemimetric c)
    (hnorm : IsNormalSemimetric c) {ℓ : ℕ} [NeZero ℓ]
    {f : Fin ℓ → X → X} {φ : Fin ℓ → ℝ → ℝ}
    (hφ : ∀ j, IsRightContinuousComparisonFunction (φ j))
    (hf : ∀ j, IsSemimetricPhiContraction c (φ j) (f j))
    {K : @NonemptyCompacts X (semimetricTopology c)}
    (hK : (K : Set X) = ⋃ j : Fin ℓ, f j '' (K : Set X))
    (p : Fin ℓ → ℝ) (hp_pos : ∀ j, 0 < p j) (hp_sum : ∑ j : Fin ℓ, p j = 1)
    {P : Finset (List (Fin ℓ))} (hP : IsMinimalCutSet (P : Set (List (Fin ℓ)))) :
    let _ : MeasurableSpace X := @borel X (semimetricTopology c)
    let μ := invariantMeasure hc hnorm hφ hf hK p
    μ = ∑ σ ∈ P, ENNReal.ofReal (wordProd p σ) • Measure.map (wordMap f σ) μ := by
  classical
  let _ : TopologicalSpace X := semimetricTopology c
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  let μ := invariantMeasure hc hnorm hφ hf hK p
  ext A hA
  have hsum_apply : ∀ (s : Finset (List (Fin ℓ))) (g : List (Fin ℓ) → Measure X),
      (∑ σ ∈ s, g σ) A = ∑ σ ∈ s, g σ A := fun s g ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]
  rw [hsum_apply]
  change invariantMeasure hc hnorm hφ hf hK p A = _
  rw [invariantMeasure_minimalCutSet_apply hc hnorm hφ hf hK p hp_pos hp_sum hP hA]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hfσ_meas : Measurable (wordMap f σ) := (wordMap_continuous hc hf σ).measurable
  rw [smul_apply, smul_eq_mul, Measure.map_apply hfσ_meas hA]

/-- Under the open set condition invariants $\bigcup_j f_j(V) \subseteq V$, pairwise disjointness
of $f_i(V)$ and $f_j(V)$ for $i \ne j$, and injectivity of each $f_j$, incomparable words
$\sigma, \tau$ have disjoint images $f_\sigma(V) \cap f_\tau(V) = \emptyset$. -/
theorem pairwise_disjoint_image_of_openSetCondition {ℓ : ℕ} {f : Fin ℓ → X → X}
    (hinj : ∀ j, Function.Injective (f j)) {V : Set X}
    (hV_inv : (⋃ j : Fin ℓ, f j '' V) ⊆ V)
    (hV_disj : Pairwise (fun i j : Fin ℓ ↦ Disjoint (f i '' V) (f j '' V)))
    {σ τ : List (Fin ℓ)} (hinc : WordsIncomparable σ τ) :
    Disjoint (wordMap f σ '' V) (wordMap f τ '' V) := by
  obtain ⟨w, i, j, hij, ⟨σ', rfl⟩, ⟨τ', rfl⟩⟩ := exists_common_prefix_of_wordsIncomparable hinc
  have hsub₁ : wordMap f (w ++ [i] ++ σ') '' V ⊆ wordMap f w '' (f i '' V) := by
    rw [List.append_assoc, wordMap_append, image_comp, wordMap_append, image_comp,
      wordMap_singleton]
    exact image_mono (image_mono (wordMap_image_subset_of_iUnion_subset hV_inv σ'))
  have hsub₂ : wordMap f (w ++ [j] ++ τ') '' V ⊆ wordMap f w '' (f j '' V) := by
    rw [List.append_assoc, wordMap_append, image_comp, wordMap_append, image_comp,
      wordMap_singleton]
    exact image_mono (image_mono (wordMap_image_subset_of_iUnion_subset hV_inv τ'))
  refine Disjoint.mono hsub₁ hsub₂ ?_
  rw [Set.disjoint_left]
  rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, heq⟩
  exact Set.disjoint_left.mp (hV_disj hij) ha (wordMap_injective hinj w heq.symm ▸ hb)

/-- Along any minimal cut-set $P$, the images $\{f_\sigma(V)\}_{\sigma \in P}$ are pairwise
disjoint under the open set condition and injectivity of $f_j$. -/
theorem pairwise_disjoint_image_of_isMinimalCutSet {ℓ : ℕ} {f : Fin ℓ → X → X}
    (hinj : ∀ j, Function.Injective (f j)) {V : Set X}
    (hV_inv : (⋃ j : Fin ℓ, f j '' V) ⊆ V)
    (hV_disj : Pairwise (fun i j : Fin ℓ ↦ Disjoint (f i '' V) (f j '' V)))
    {P : Set (List (Fin ℓ))} (hP : IsMinimalCutSet P) :
    P.PairwiseDisjoint (fun σ ↦ wordMap f σ '' V) :=
  fun _ hσ _ hτ hne ↦
    pairwise_disjoint_image_of_openSetCondition hinj hV_inv hV_disj
      (hP.wordsIncomparable hσ hτ hne)

/-- Scale cut-set $\Pi_\theta = \{\sigma \in \{1, \dots, \ell\}^* \mid \sigma \ne [] \land
r_\sigma \le \theta < r_{\sigma'}\}$, where $\sigma' = \sigma.\mathrm{dropLast}$. -/
def scaleCutSet {ℓ : ℕ} (r : Fin ℓ → ℝ) (θ : ℝ) : Set (List (Fin ℓ)) :=
  {σ : List (Fin ℓ) | σ ≠ [] ∧ wordProd r σ ≤ θ ∧ θ < wordProd r σ.dropLast}

/-- Equational unfolding of `scaleCutSet`. -/
theorem scaleCutSet_def {ℓ : ℕ} (r : Fin ℓ → ℝ) (θ : ℝ) :
    scaleCutSet r θ =
      {σ : List (Fin ℓ) | σ ≠ [] ∧ wordProd r σ ≤ θ ∧ θ < wordProd r σ.dropLast} := by rfl

/-- Membership characterization for `scaleCutSet`. -/
@[simp]
theorem mem_scaleCutSet_iff {ℓ : ℕ} {r : Fin ℓ → ℝ} {θ : ℝ} {σ : List (Fin ℓ)} :
    σ ∈ scaleCutSet r θ ↔ σ ≠ [] ∧ wordProd r σ ≤ θ ∧ θ < wordProd r σ.dropLast := by rfl

/-- Since `wordProd r [] = 1`, `σ ≠ []` is automatic in `scaleCutSet r θ` for all `θ : ℝ`. -/
theorem mem_scaleCutSet_iff_le_and_lt {ℓ : ℕ} {r : Fin ℓ → ℝ} {θ : ℝ} {σ : List (Fin ℓ)} :
    σ ∈ scaleCutSet r θ ↔ wordProd r σ ≤ θ ∧ θ < wordProd r σ.dropLast := by
  rw [mem_scaleCutSet_iff]
  refine ⟨fun h ↦ h.2, fun ⟨h1, h2⟩ ↦ ⟨?_, h1, h2⟩⟩
  rintro rfl
  simp only [wordProd_nil, List.dropLast_nil] at h1 h2
  linarith

/-- Rescaled membership characterization for $\Pi_b = \mathrm{scaleCutSet}\,r\,(b / D)$ when
$D > 0$: $r_\sigma D \le b < r_{\sigma'} D$. -/
theorem mem_scaleCutSet_div_iff {ℓ : ℕ} {r : Fin ℓ → ℝ} {b D : ℝ} (hD : 0 < D)
    {σ : List (Fin ℓ)} :
    σ ∈ scaleCutSet r (b / D) ↔
      σ ≠ [] ∧ wordProd r σ * D ≤ b ∧ b < wordProd r σ.dropLast * D := by
  rw [mem_scaleCutSet_iff, le_div_iff₀ hD, div_lt_iff₀ hD]

/-- Lower bound $\theta r_{\min} < r_\sigma$ for every $\sigma$ in `scaleCutSet r θ` when
$r_j > 0$ and $\theta > 0$. -/
theorem mul_minRatio_lt_wordProd_of_mem_scaleCutSet {ℓ : ℕ} [NeZero ℓ] {r : Fin ℓ → ℝ}
    (hr0 : ∀ j, 0 < r j) {θ : ℝ} (hθ : 0 < θ) {σ : List (Fin ℓ)}
    (hσ : σ ∈ scaleCutSet r θ) :
    θ * minRatio r < wordProd r σ := by
  obtain ⟨hne, _, hlt⟩ := mem_scaleCutSet_iff.mp hσ
  rw [wordProd_dropLast_mul_getLast r hne]
  have hmin_pos : 0 < minRatio r := minRatio_pos hr0
  have hdrop_pos : 0 < wordProd r σ.dropLast := hθ.trans hlt
  calc θ * minRatio r < wordProd r σ.dropLast * minRatio r :=
        mul_lt_mul_of_pos_right hlt hmin_pos
    _ ≤ wordProd r σ.dropLast * r (σ.getLast hne) :=
        mul_le_mul_of_nonneg_left (minRatio_le r (σ.getLast hne)) hdrop_pos.le

/-- When $\theta < r_{\min}$, every word in `scaleCutSet r θ` has length at least $2$. -/
theorem two_le_length_of_mem_scaleCutSet {ℓ : ℕ} [NeZero ℓ] {r : Fin ℓ → ℝ} {θ : ℝ}
    (hθ : θ < minRatio r) {σ : List (Fin ℓ)} (hσ : σ ∈ scaleCutSet r θ) :
    2 ≤ σ.length := by
  obtain ⟨hne, hle, _⟩ := mem_scaleCutSet_iff.mp hσ
  rcases σ with _ | ⟨j, _ | ⟨_, _⟩⟩
  · exact absurd rfl hne
  · rw [wordProd_singleton] at hle
    exact absurd ((minRatio_le r j).trans hle) (not_le_of_gt hθ)
  · simp

/-- For every $\theta \in (0, 1)$ and ratios $r_j \in (0, 1)$ on `Fin ℓ` ($\ell \ge 1$),
`scaleCutSet r θ` is a minimal cut-set. -/
theorem isMinimalCutSet_scaleCutSet {ℓ : ℕ} [NeZero ℓ] {r : Fin ℓ → ℝ}
    (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    IsMinimalCutSet (scaleCutSet r θ) := by
  classical
  refine isMinimalCutSet_iff.mpr ⟨isCutSet_iff.mpr fun ξ ↦ ?_, fun σ hσ τ hτ hpref ↦ ?_⟩
  · have htend : Tendsto (fun n : ℕ ↦ maxRatio r ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (maxRatio_pos hr0).le (maxRatio_lt_one hr1)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend.eventually (Iio_mem_nhds hθ0))
    have hex : ∃ n : ℕ, wordProd r (prefixWord ξ n) ≤ θ := by
      refine ⟨N, ?_⟩
      have h1 := wordProd_le_pow_maxRatio (fun j ↦ (hr0 j).le) (prefixWord ξ N)
      rw [prefixWord_length] at h1
      exact h1.trans (hN N le_rfl).le
    let n := Nat.find hex
    have hn_le : wordProd r (prefixWord ξ n) ≤ θ := Nat.find_spec hex
    have hn_ne : n ≠ 0 := by
      intro hn0
      have h0 : wordProd r (prefixWord ξ 0) ≤ θ := hn0 ▸ hn_le
      simp only [prefixWord_zero, wordProd_nil] at h0
      linarith
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn_ne
    have hm_lt : m < n := by omega
    have hm_gt : θ < wordProd r (prefixWord ξ m) := lt_of_not_ge (Nat.find_min hex hm_lt)
    have hm1_le : wordProd r (prefixWord ξ (m + 1)) ≤ θ := by simpa [hm] using hn_le
    refine ⟨prefixWord ξ (m + 1), mem_scaleCutSet_iff.mpr ⟨?_, hm1_le, ?_⟩,
      isWordPrefixOfSeq_prefixWord ξ (m + 1)⟩
    · intro hnil
      have hlen := congrArg List.length hnil
      simp at hlen
    · rw [prefixWord_succ, List.dropLast_concat]
      exact hm_gt
  · obtain ⟨u, rfl⟩ := hpref
    by_contra hu_ne
    have hu_arr : u ≠ [] := fun h ↦ hu_ne (by simp [h])
    obtain ⟨_, hσ_le, _⟩ := mem_scaleCutSet_iff.mp hσ
    obtain ⟨_, _, hτ_gt⟩ := mem_scaleCutSet_iff.mp hτ
    rw [List.dropLast_append_of_ne_nil hu_arr, wordProd_append] at hτ_gt
    have hu_le_one : wordProd r u.dropLast ≤ 1 :=
      wordProd_le_one (fun j ↦ (hr0 j).le) (fun j ↦ (hr1 j).le) u.dropLast
    have hprod_le : wordProd r σ * wordProd r u.dropLast ≤ wordProd r σ :=
      mul_le_of_le_one_right (wordProd_pos hr0 σ).le hu_le_one
    linarith

/-- Distinct words in `scaleCutSet r θ` (for $0 < \theta < 1$) are incomparable. -/
theorem wordsIncomparable_of_mem_scaleCutSet {ℓ : ℕ} [NeZero ℓ] {r : Fin ℓ → ℝ}
    (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {σ τ : List (Fin ℓ)} (hσ : σ ∈ scaleCutSet r θ) (hτ : τ ∈ scaleCutSet r θ) (hne : σ ≠ τ) :
    WordsIncomparable σ τ :=
  (isMinimalCutSet_scaleCutSet hr0 hr1 hθ0 hθ1).wordsIncomparable hσ hτ hne

/-- When $\theta \ge 1$ and $0 \le r_j \le 1$, `scaleCutSet r θ` is empty. -/
theorem scaleCutSet_eq_empty_of_one_le {ℓ : ℕ} {r : Fin ℓ → ℝ} (hr0 : ∀ j, 0 ≤ r j)
    (hr1 : ∀ j, r j ≤ 1) {θ : ℝ} (hθ : 1 ≤ θ) :
    scaleCutSet r θ = ∅ := by
  ext σ
  simp only [mem_scaleCutSet_iff, mem_empty_iff_false, iff_false, not_and]
  intro _ _ hgt
  exact absurd (hgt.trans_le (wordProd_le_one hr0 hr1 σ.dropLast)) (not_lt_of_ge hθ)

/-- For $\theta > 0$ and $r_j \in (0, 1)$ on `Fin ℓ` ($\ell \ge 1$), `scaleCutSet r θ` is nonempty
if and only if $\theta < 1$. -/
theorem scaleCutSet_nonempty_iff {ℓ : ℕ} [NeZero ℓ] {r : Fin ℓ → ℝ}
    (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1) {θ : ℝ} (hθ0 : 0 < θ) :
    (scaleCutSet r θ).Nonempty ↔ θ < 1 := by
  refine ⟨fun ⟨σ, hσ⟩ ↦ ?_, fun hθ1 ↦ ?_⟩
  · obtain ⟨_, _, hgt⟩ := mem_scaleCutSet_iff.mp hσ
    exact hgt.trans_le (wordProd_le_one (fun j ↦ (hr0 j).le) (fun j ↦ (hr1 j).le) σ.dropLast)
  · obtain ⟨σ, hσ, _⟩ := (isMinimalCutSet_scaleCutSet hr0 hr1 hθ0 hθ1).1 (fun _ ↦ 0)
    exact ⟨σ, hσ⟩

/-- `scaleCutSet r θ` is finite for every $\theta \in \mathbb{R}$ when $r_j \in (0, 1)$. -/
theorem finite_scaleCutSet {ℓ : ℕ} {r : Fin ℓ → ℝ} (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1)
    (θ : ℝ) : (scaleCutSet r θ).Finite := by
  cases ℓ with
  | zero =>
    have hempty : scaleCutSet r θ = ∅ := by
      ext σ; cases σ with | nil => simp | cons j _ => exact Fin.elim0 j
    rw [hempty]; exact finite_empty
  | succ _ =>
    by_cases hθ0 : 0 < θ
    · by_cases hθ1 : θ < 1
      · exact (isMinimalCutSet_scaleCutSet hr0 hr1 hθ0 hθ1).finite
      · rw [scaleCutSet_eq_empty_of_one_le (fun j ↦ (hr0 j).le) (fun j ↦ (hr1 j).le)
          (not_lt.mp hθ1)]
        exact finite_empty
    · have hempty : scaleCutSet r θ = ∅ := by
        ext σ
        simp only [mem_scaleCutSet_iff, mem_empty_iff_false, iff_false, not_and]
        intro _ hle _
        linarith [wordProd_pos hr0 σ, not_lt.mp hθ0]
      rw [hempty]; exact finite_empty

/-- `Finset` realization of `scaleCutSet r θ` when $r_j \in (0, 1)$. -/
noncomputable def scaleCutFinset {ℓ : ℕ} {r : Fin ℓ → ℝ} (hr0 : ∀ j, 0 < r j)
    (hr1 : ∀ j, r j < 1) (θ : ℝ) : Finset (List (Fin ℓ)) :=
  (finite_scaleCutSet hr0 hr1 θ).toFinset

/-- Equational unfolding of `scaleCutFinset`. -/
theorem scaleCutFinset_def {ℓ : ℕ} {r : Fin ℓ → ℝ} (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1)
    (θ : ℝ) : scaleCutFinset hr0 hr1 θ = (finite_scaleCutSet hr0 hr1 θ).toFinset := by rfl

/-- Membership in `scaleCutFinset` agrees with membership in `scaleCutSet`. -/
@[simp]
theorem mem_scaleCutFinset_iff {ℓ : ℕ} {r : Fin ℓ → ℝ} {hr0 : ∀ j, 0 < r j}
    {hr1 : ∀ j, r j < 1} {θ : ℝ} {σ : List (Fin ℓ)} :
    σ ∈ scaleCutFinset hr0 hr1 θ ↔ σ ∈ scaleCutSet r θ := by
  rw [scaleCutFinset_def, Set.Finite.mem_toFinset]

/-- Coercion of `scaleCutFinset` to `Set (List (Fin ℓ))` equals `scaleCutSet r θ`. -/
@[simp]
theorem coe_scaleCutFinset {ℓ : ℕ} {r : Fin ℓ → ℝ} (hr0 : ∀ j, 0 < r j) (hr1 : ∀ j, r j < 1)
    (θ : ℝ) : (scaleCutFinset hr0 hr1 θ : Set (List (Fin ℓ))) = scaleCutSet r θ := by
  rw [scaleCutFinset_def, Set.Finite.coe_toFinset]

end CutSets

end Papers.arxiv_2608_16817
