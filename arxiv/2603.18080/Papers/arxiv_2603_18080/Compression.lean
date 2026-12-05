module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Shvets, "Growing Alphabets in
   Canonical Shuffle Experiments: Likelihood-Ratio Laws, Estimation Bounds, and Low-Budget
   Equivariant Design", arXiv:2603.18080 (v2), https://arxiv.org/abs/2603.18080v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_18080.Model
public import PaperLib.Probability.PopoviciuVariance

/-!
# Likelihood-Ratio Quotient Compression in Canonical Shuffle Experiments

This module formalizes Section 3 of Alex Shvets, *"Growing Alphabets in Canonical Shuffle
Experiments: Likelihood-Ratio Laws, Estimation Bounds, and Low-Budget Equivariant Design"*
(`arXiv:2603.18080v2`):

1. **Exact canonical likelihood ratio (Lemma 3.1)**:
   $L_{n,d}^{ab}(N) = \frac{1}{n} \sum_{y \in Y} N_y w_{ab,d}(y)$
   (`canonicalLR`, `altHistDist_eq_canonicalLR_mul_nullHistDist`, `canonicalLR_eq_div`).
2. **LR-quotient compression (Theorem 3.2)**:
   grouping outputs into likelihood-ratio level sets $B_r = \{y \in Y : w_{ab,d}(y) = r\}$ for
   $r \in \mathcal{R}_{ab,d}$ yields the multinomial quotient histogram law
   (`lrQuotientNullDist_eq_nullHistDist_lrQuotientChannel`), the compressed likelihood ratio
   (`canonicalLR_eq_sum_lrBlockCount`), and exact sufficiency /
   Markov experiment equivalence via the parameter-free backward kernel
   (`altHistDist_div_lrQuotientAltDist_eq_nullHistDist_div`,
   `compKernel_lrQuotient_lrBackwardKernel`).
3. **The correct invariant (Corollary 3.3)**:
   the canonical shuffle experiment and its privacy curves depend only on the pushforward law
   $\nu_{ab,d} = P_d^a \circ w_{ab,d}^{-1}$ (`lrPushforwardMeasure`,
   `lrQuotient_eq_of_lrPushforwardMeasure_eq`,
   `oneSidedPrivacyCurve_eq_of_lrPushforwardMeasure_eq`,
   `twoSidedPrivacyCurve_eq_of_lrPushforwardMeasure_eq`).

## Main declarations

- `Papers.arxiv_2603_18080.canonicalLR`, `Papers.arxiv_2603_18080.lrRange`,
  `Papers.arxiv_2603_18080.lrLevelSet`, `Papers.arxiv_2603_18080.lrBlockCount`,
  `Papers.arxiv_2603_18080.lrBlockHist`
- `Papers.arxiv_2603_18080.altHistDist_eq_canonicalLR_mul_nullHistDist`,
  `Papers.arxiv_2603_18080.canonicalLR_eq_sum_lrBlockCount`,
  `Papers.arxiv_2603_18080.compKernel_lrQuotient_lrBackwardKernel`
- `Papers.arxiv_2603_18080.lrPushforwardMeasure`,
  `Papers.arxiv_2603_18080.lrQuotient_eq_of_lrPushforwardMeasure_eq`,
  `Papers.arxiv_2603_18080.oneSidedPrivacyCurve_eq_of_lrPushforwardMeasure_eq`,
  `Papers.arxiv_2603_18080.twoSidedPrivacyCurve_eq_of_lrPushforwardMeasure_eq`

## Source correspondence

- `04__.tex` (`arXiv:2603.18080v2`):
  Section 3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Finset
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2603_18080

/-! ### Section 3: Exact Canonical Likelihood Ratio and LR-Quotient Compression -/

section LRQuotientCompression

variable {X Y : Type*}

/-- The canonical likelihood ratio
$L_{n,d}^{ab}(N) := \frac{1}{n} \sum_{y \in Y} N_y w_{ab,d}(y)$
(Equation `\label{eq:canonical-lr}`). -/
noncomputable def canonicalLR [Fintype Y] (W : X → Y → ℝ) (a b : X) {n : ℕ}
    (N : ValidHist (Y := Y) n) : ℝ :=
  (1 / (n : ℝ)) * ∑ y : Y, (N.1 y : ℝ) * pairwiseLR W a b y

/-- Unfolding formula for `canonicalLR`. -/
lemma canonicalLR_def [Fintype Y] (W : X → Y → ℝ) (a b : X) {n : ℕ}
    (N : ValidHist (Y := Y) n) :
    canonicalLR W a b N = (1 / (n : ℝ)) * ∑ y : Y, (N.1 y : ℝ) * pairwiseLR W a b y :=
  rfl

/-- Pullback of `canonicalLR` along `tupleToHist` is the empirical average of the single-sample
likelihood ratios $\frac{1}{n} \sum_{i=1}^n w_{ab}(y_i)$. -/
theorem canonicalLR_tupleToHist [Fintype Y] [DecidableEq Y]
    (W : X → Y → ℝ) (a b : X) {n : ℕ} (y : Fin n → Y) :
    canonicalLR W a b (tupleToHist y) = (1 / (n : ℝ)) * ∑ i : Fin n, pairwiseLR W a b (y i) := by
  rw [canonicalLR_def, sum_tuple_eq_sum_tupleToHist]

/-- **Exact canonical likelihood ratio identity** (Lemma 3.1, `\label{lem:canonical-LR}` and
Equation `\label{eq:canonical-lr}`): for every histogram $N \in \mathrm{ValidHist}\,n$,
$Q_{n,d}^{ab}(N) = L_{n,d}^{ab}(N) P_{n,d}^{ab}(N)$. -/
theorem altHistDist_eq_canonicalLR_mul_nullHistDist [Fintype Y] [DecidableEq Y]
    {W : X → Y → ℝ} (hpos : HasFullSupport W) (a b : X) {n : ℕ} (i₀ : Fin n)
    (N : ValidHist (Y := Y) n) :
    altHistDist W a b i₀ N = canonicalLR W a b N * nullHistDist W a n N := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos i₀).ne'
  have hsum_idx : (n : ℝ) * altHistDist W a b i₀ N =
      ∑ i : Fin n, altHistDist W a b i N := by
    rw [Finset.sum_congr rfl fun i _ ↦ (altHistDist_congr_index W a b i₀ i N).symm,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hfiber : ∑ i : Fin n, altHistDist W a b i N =
      (n : ℝ) * (canonicalLR W a b N * nullHistDist W a n N) := by
    simp only [altHistDist_def]
    rw [Finset.sum_comm]
    have hinner : ∀ y ∈ Finset.univ.filter (fun y : Fin n → Y ↦ tupleToHist y = N),
        ∑ i : Fin n, altTupleDistAt W a b i y =
          (n : ℝ) * canonicalLR W a b N * nullTupleDist W a n y := by
      intro y hy
      have hyN : tupleToHist y = N := (Finset.mem_filter.mp hy).2
      simp_rw [altTupleDistAt_eq_pairwiseLR_mul_nullTupleDist hpos a b _ y]
      rw [← Finset.sum_mul, ← hyN, canonicalLR_tupleToHist]
      field_simp
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, mul_assoc, ← nullHistDist_def]
  exact mul_left_cancel₀ hn_ne (hsum_idx.trans hfiber)

/-- Ratio form of Lemma 3.1:
$Q_{n,d}^{ab}(N) / P_{n,d}^{ab}(N) = \frac{1}{n} \sum_{y \in Y} N_y w_{ab,d}(y)$. -/
theorem canonicalLR_eq_div [Fintype Y] [DecidableEq Y]
    {W : X → Y → ℝ} (hpos : HasFullSupport W) (a b : X) {n : ℕ} (i₀ : Fin n)
    (N : ValidHist (Y := Y) n) (hP : nullHistDist W a n N ≠ 0) :
    altHistDist W a b i₀ N / nullHistDist W a n N =
      (1 / (n : ℝ)) * ∑ y : Y, (N.1 y : ℝ) * pairwiseLR W a b y := by
  rw [altHistDist_eq_canonicalLR_mul_nullHistDist hpos a b i₀ N,
    mul_div_cancel_right₀ _ hP, canonicalLR_def]

/-- The finite set $\mathcal{R}_{ab,d} := \{w_{ab,d}(y) : y \in Y\}$ of distinct pairwise
likelihood-ratio values. -/
noncomputable def lrRange [Fintype Y] (W : X → Y → ℝ) (a b : X) : Finset ℝ :=
  let _ := Classical.decEq ℝ
  Finset.univ.image (pairwiseLR W a b)

/-- Unfolding formula for `lrRange`. -/
lemma lrRange_def [Fintype Y] (W : X → Y → ℝ) (a b : X) :
    lrRange W a b = let _ := Classical.decEq ℝ; Finset.univ.image (pairwiseLR W a b) :=
  rfl

/-- Classical decidable equality on the finite subtype `lrRange W a b` (local to `Compression`). -/
noncomputable local instance instDecidableEqLrRange [Fintype Y] (W : X → Y → ℝ) (a b : X) :
    DecidableEq (lrRange W a b) :=
  Classical.decEq _

/-- Membership in `lrRange W a b`. -/
@[simp, grind =]
lemma mem_lrRange_iff [Fintype Y] (W : X → Y → ℝ) (a b : X) (r : ℝ) :
    r ∈ lrRange W a b ↔ ∃ y : Y, pairwiseLR W a b y = r := by
  classical
  simp only [lrRange_def, Finset.mem_image, Finset.mem_univ, true_and]

/-- Every value $r \in \mathcal{R}_{ab,d}$ lies in $[e^{-\varepsilon_0}, e^{\varepsilon_0}]$ for an
$\varepsilon_0$-LDP channel with full support. -/
theorem lrRange_subset_Icc_of_isLDP [Fintype Y] {W : X → Y → ℝ} {ε₀ : ℝ}
    (hW : IsLDP W ε₀) (hpos : HasFullSupport W) (a b : X) :
    (lrRange W a b : Set ℝ) ⊆ Set.Icc (Real.exp (-ε₀)) (Real.exp ε₀) := by
  rintro r hr
  rw [Finset.mem_coe, mem_lrRange_iff] at hr
  rcases hr with ⟨y, rfl⟩
  exact pairwiseLR_mem_Icc_of_isLDP hW hpos a b y

/-- The likelihood-ratio level set $B_r := \{y \in Y : w_{ab,d}(y) = r\}$. -/
noncomputable def lrLevelSet [Fintype Y] (W : X → Y → ℝ) (a b : X) (r : ℝ) : Finset Y :=
  let _ := Classical.decEq ℝ
  Finset.univ.filter fun y : Y ↦ pairwiseLR W a b y = r

/-- Unfolding formula for `lrLevelSet`. -/
lemma lrLevelSet_def [Fintype Y] (W : X → Y → ℝ) (a b : X) (r : ℝ) :
    lrLevelSet W a b r =
      let _ := Classical.decEq ℝ
      Finset.univ.filter fun y : Y ↦ pairwiseLR W a b y = r :=
  rfl

/-- Membership in `lrLevelSet W a b r`. -/
@[simp, grind =]
lemma mem_lrLevelSet_iff [Fintype Y] (W : X → Y → ℝ) (a b : X) (r : ℝ) (y : Y) :
    y ∈ lrLevelSet W a b r ↔ pairwiseLR W a b y = r := by
  classical
  simp only [lrLevelSet_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The block count $M_r(N) := \sum_{y \in B_r} N_y$ on the likelihood-ratio level set $B_r$. -/
noncomputable def lrBlockCount [Fintype Y] (W : X → Y → ℝ) (a b : X) {n : ℕ}
    (N : ValidHist (Y := Y) n) (r : lrRange W a b) : ℕ :=
  ∑ y ∈ lrLevelSet W a b r.1, N.1 y

/-- Unfolding formula for `lrBlockCount`. -/
lemma lrBlockCount_def [Fintype Y] (W : X → Y → ℝ) (a b : X) {n : ℕ}
    (N : ValidHist (Y := Y) n) (r : lrRange W a b) :
    lrBlockCount W a b N r = ∑ y ∈ lrLevelSet W a b r.1, N.1 y :=
  rfl

/-- The block counts $M_r(N)$ across $r \in \mathcal{R}_{ab,d}$ sum to $n$. -/
lemma sum_lrBlockCount [Fintype Y] (W : X → Y → ℝ) (a b : X) {n : ℕ}
    (N : ValidHist (Y := Y) n) :
    ∑ r : lrRange W a b, lrBlockCount W a b N r = n := by
  classical
  simp only [lrBlockCount_def]
  rw [Finset.sum_coe_sort (lrRange W a b) (fun r ↦ ∑ y ∈ lrLevelSet W a b r, N.1 y)]
  simp only [lrRange_def, lrLevelSet_def]
  rw [Finset.sum_fiberwise_of_maps_to (fun y _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ y))]
  exact N.2

/-- The compressed quotient histogram $M(N) = (M_r(N))_{r \in \mathcal{R}_{ab,d}}$ in
`ValidHist (Y := lrRange W a b) n`. -/
noncomputable def lrBlockHist [Fintype Y] (W : X → Y → ℝ) (a b : X) {n : ℕ}
    (N : ValidHist (Y := Y) n) : ValidHist (Y := lrRange W a b) n :=
  ⟨lrBlockCount W a b N, sum_lrBlockCount W a b N⟩

/-- Unfolding formula for `lrBlockHist`. -/
lemma lrBlockHist_def [Fintype Y] (W : X → Y → ℝ) (a b : X) {n : ℕ}
    (N : ValidHist (Y := Y) n) :
    lrBlockHist W a b N = ⟨lrBlockCount W a b N, sum_lrBlockCount W a b N⟩ :=
  rfl

/-- Coordinatewise evaluation of `lrBlockHist W a b N`. -/
@[simp, grind =]
lemma lrBlockHist_apply [Fintype Y] (W : X → Y → ℝ) (a b : X) {n : ℕ}
    (N : ValidHist (Y := Y) n) (r : lrRange W a b) :
    (lrBlockHist W a b N).1 r = lrBlockCount W a b N r :=
  rfl

/-- The canonical projection $y \mapsto w_{ab}(y)$ into the finite subtype `lrRange W a b`. -/
noncomputable def lrProj [Fintype Y] (W : X → Y → ℝ) (a b : X) (y : Y) : lrRange W a b :=
  ⟨pairwiseLR W a b y, (mem_lrRange_iff W a b (pairwiseLR W a b y)).mpr ⟨y, rfl⟩⟩

/-- Unfolding formula for `lrProj`. -/
lemma lrProj_def [Fintype Y] (W : X → Y → ℝ) (a b : X) (y : Y) :
    lrProj W a b y =
      ⟨pairwiseLR W a b y, (mem_lrRange_iff W a b (pairwiseLR W a b y)).mpr ⟨y, rfl⟩⟩ :=
  rfl

/-- Value of `lrProj W a b y` in $\mathbb{R}$. -/
@[simp, grind =]
lemma lrProj_coe [Fintype Y] (W : X → Y → ℝ) (a b : X) (y : Y) :
    (lrProj W a b y : ℝ) = pairwiseLR W a b y :=
  rfl

/-- Applying `lrBlockHist` to `tupleToHist y` coincides with the histogram of the projected tuple
`lrProj W a b ∘ y`. -/
theorem lrBlockHist_tupleToHist [Fintype Y] [DecidableEq Y]
    (W : X → Y → ℝ) (a b : X) {n : ℕ} (y : Fin n → Y) :
    lrBlockHist W a b (tupleToHist y) = tupleToHist (lrProj W a b ∘ y) := by
  classical
  ext r
  simp only [lrBlockHist_apply, lrBlockCount_def, tupleToHist_apply, histOfTuple_def,
    Function.comp_apply]
  rw [← Finset.card_biUnion]
  · congr 1
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_lrLevelSet_iff, Subtype.ext_iff, lrProj_coe]
    exact ⟨fun ⟨z, hz, hyz⟩ ↦ hyz ▸ hz, fun h ↦ ⟨y i, h, rfl⟩⟩
  · intro y₁ _ y₂ _ hne
    exact Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ hne (h1.symm.trans h2)

/-- Null block probability $p_r := P_d^a(B_r) = \sum_{y \in B_r} W(a, y)$ on `lrRange W a b`. -/
noncomputable def lrBlockProb [Fintype Y] (W : X → Y → ℝ) (a b : X) (r : lrRange W a b) : ℝ :=
  ∑ y ∈ lrLevelSet W a b r.1, W a y

/-- Unfolding formula for `lrBlockProb`. -/
lemma lrBlockProb_def [Fintype Y] (W : X → Y → ℝ) (a b : X) (r : lrRange W a b) :
    lrBlockProb W a b r = ∑ y ∈ lrLevelSet W a b r.1, W a y :=
  rfl

/-- Quotient channel on `lrRange W a b` whose row at $a$ is $p_r = P_d^a(B_r)$ and whose row at
$b$ is $r \cdot p_r = P_d^b(B_r)$. -/
noncomputable def lrQuotientChannel [Fintype Y] (W : X → Y → ℝ) (a b : X)
    (x : X) (r : lrRange W a b) : ℝ :=
  ∑ y ∈ lrLevelSet W a b r.1, W x y

/-- Unfolding formula for `lrQuotientChannel`. -/
lemma lrQuotientChannel_def [Fintype Y] (W : X → Y → ℝ) (a b : X)
    (x : X) (r : lrRange W a b) :
    lrQuotientChannel W a b x r = ∑ y ∈ lrLevelSet W a b r.1, W x y :=
  rfl

/-- Pointwise evaluation of `lrQuotientChannel`. -/
@[simp, grind =]
lemma lrQuotientChannel_apply [Fintype Y] (W : X → Y → ℝ) (a b : X)
    (x : X) (r : lrRange W a b) :
    lrQuotientChannel W a b x r = ∑ y ∈ lrLevelSet W a b r.1, W x y :=
  rfl

/-- Pushforward law of the quotient statistic $M = \mathrm{lrBlockHist}(N)$ under $P_{n,d}^{ab}$. -/
noncomputable def lrQuotientNullDist [Fintype Y] [DecidableEq Y] (W : X → Y → ℝ) (a b : X) (n : ℕ)
    (m : ValidHist (Y := lrRange W a b) n) : ℝ :=
  ∑ N ∈ Finset.univ.filter (fun N : ValidHist (Y := Y) n ↦ lrBlockHist W a b N = m),
    nullHistDist W a n N

/-- Unfolding formula for `lrQuotientNullDist`. -/
lemma lrQuotientNullDist_def [Fintype Y] [DecidableEq Y] (W : X → Y → ℝ) (a b : X) (n : ℕ)
    (m : ValidHist (Y := lrRange W a b) n) :
    lrQuotientNullDist W a b n m =
      ∑ N ∈ Finset.univ.filter (fun N : ValidHist (Y := Y) n ↦ lrBlockHist W a b N = m),
        nullHistDist W a n N :=
  rfl

/-- Pushforward law of the quotient statistic $M = \mathrm{lrBlockHist}(N)$ under $Q_{n,d}^{ab}$. -/
noncomputable def lrQuotientAltDist [Fintype Y] [DecidableEq Y] (W : X → Y → ℝ) (a b : X)
    {n : ℕ} (i₀ : Fin n) (m : ValidHist (Y := lrRange W a b) n) : ℝ :=
  ∑ N ∈ Finset.univ.filter (fun N : ValidHist (Y := Y) n ↦ lrBlockHist W a b N = m),
    altHistDist W a b i₀ N

/-- Unfolding formula for `lrQuotientAltDist`. -/
lemma lrQuotientAltDist_def [Fintype Y] [DecidableEq Y] (W : X → Y → ℝ) (a b : X)
    {n : ℕ} (i₀ : Fin n) (m : ValidHist (Y := lrRange W a b) n) :
    lrQuotientAltDist W a b i₀ m =
      ∑ N ∈ Finset.univ.filter (fun N : ValidHist (Y := Y) n ↦ lrBlockHist W a b N = m),
        altHistDist W a b i₀ N :=
  rfl

/-- **LR-quotient compression, Part (i)** (Theorem 3.2(i)): under
$P_{n,d}^{ab}$, the block count vector $M$ follows the multinomial law
$\mathrm{Mult}(n; (p_r)_{r \in \mathcal{R}_{ab,d}})$ generated by $p_r = P_d^a(B_r)$. -/
theorem lrQuotientNullDist_eq_nullHistDist_lrQuotientChannel [Fintype Y] [DecidableEq Y]
    (W : X → Y → ℝ) (a b : X) (n : ℕ) (m : ValidHist (Y := lrRange W a b) n) :
    lrQuotientNullDist W a b n m = nullHistDist (lrQuotientChannel W a b) a n m := by
  classical
  simp only [lrQuotientNullDist_def, nullHistDist_def]
  rw [← Finset.sum_biUnion]
  · have hset :
        (Finset.univ.filter fun N : ValidHist (Y := Y) n ↦ lrBlockHist W a b N = m).biUnion
          (fun N ↦ Finset.univ.filter fun y : Fin n → Y ↦ tupleToHist y = N) =
        Finset.univ.filter (fun y : Fin n → Y ↦ tupleToHist (lrProj W a b ∘ y) = m) := by
      ext y
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨N, hNm, hyN⟩ ↦ by rw [← hNm, ← hyN, lrBlockHist_tupleToHist],
        fun h ↦ ⟨tupleToHist y, by rw [lrBlockHist_tupleToHist, h], rfl⟩⟩
    rw [hset, ← Finset.sum_fiberwise_of_maps_to
      (g := fun y : Fin n → Y ↦ lrProj W a b ∘ y)
      (t := Finset.univ.filter fun u : Fin n → lrRange W a b ↦ tupleToHist u = m)
      (fun y hy ↦ by
        rw [Finset.mem_filter] at hy ⊢
        exact ⟨Finset.mem_univ _, hy.2⟩)]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hum : tupleToHist u = m := (Finset.mem_filter.mp hu).2
    simp only [nullTupleDist_def, lrQuotientChannel_apply]
    have hpi :
        ((Finset.univ.filter fun y : Fin n → Y ↦
          tupleToHist (lrProj W a b ∘ y) = m).filter fun y ↦ (lrProj W a b ∘ y) = u) =
        Fintype.piFinset (fun i : Fin n ↦ lrLevelSet W a b (u i).1) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
        mem_lrLevelSet_iff]
      refine ⟨fun h i ↦ congr_arg Subtype.val (congr_fun h.2 i), fun h ↦ ?_⟩
      have hu_eq : lrProj W a b ∘ y = u := funext fun i ↦ Subtype.ext (h i)
      exact ⟨hu_eq ▸ hum, hu_eq⟩
    rw [hpi, ← Finset.prod_univ_sum]
  · intro N₁ _ N₂ _ hne
    exact Finset.disjoint_filter.mpr fun y _ h1 h2 ↦ hne (h1.symm.trans h2)

/-- The compressed likelihood-ratio functional
$m \mapsto \frac{1}{n} \sum_{r \in \mathcal{R}_{ab,d}} r \, m_r$ on quotient histograms. -/
noncomputable def compressedLR [Fintype Y] (W : X → Y → ℝ) (a b : X) {n : ℕ}
    (m : ValidHist (Y := lrRange W a b) n) : ℝ :=
  (1 / (n : ℝ)) * ∑ r : lrRange W a b, r.1 * (m.1 r : ℝ)

/-- Unfolding formula for `compressedLR`. -/
lemma compressedLR_def [Fintype Y] (W : X → Y → ℝ) (a b : X) {n : ℕ}
    (m : ValidHist (Y := lrRange W a b) n) :
    compressedLR W a b m = (1 / (n : ℝ)) * ∑ r : lrRange W a b, r.1 * (m.1 r : ℝ) :=
  rfl

/-- **LR-quotient compression, Part (ii)** (Theorem 3.2(ii), `\label{thm:compression}` and
Equation `\label{eq:compressed-lr}`): the exact canonical likelihood ratio factors through the
quotient histogram $M = \mathrm{lrBlockHist}(N)$ as
$L_{n,d}^{ab}(N) = \frac{1}{n} \sum_{r \in \mathcal{R}_{ab,d}} r \, M_r(N)$. -/
theorem canonicalLR_eq_sum_lrBlockCount [Fintype Y] (W : X → Y → ℝ) (a b : X) {n : ℕ}
    (N : ValidHist (Y := Y) n) :
    canonicalLR W a b N =
      (1 / (n : ℝ)) * ∑ r : lrRange W a b, r.1 * (lrBlockCount W a b N r : ℝ) := by
  classical
  rw [canonicalLR_def]
  congr 1
  simp only [lrBlockCount_def, Nat.cast_sum, Finset.mul_sum]
  rw [Finset.sum_coe_sort (lrRange W a b)
    (fun r ↦ ∑ x ∈ lrLevelSet W a b r, r * (N.1 x : ℝ))]
  simp only [lrRange_def, lrLevelSet_def]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := pairwiseLR W a b) (t := Finset.univ.image (pairwiseLR W a b))
    (fun y _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ y))]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun y hy ↦ ?_
  have hyr : pairwiseLR W a b y = r := (Finset.mem_filter.mp hy).2
  rw [hyr, mul_comm]

/-- Restated factorization `canonicalLR W a b N = compressedLR W a b (lrBlockHist W a b N)`. -/
theorem canonicalLR_eq_compressedLR [Fintype Y] (W : X → Y → ℝ) (a b : X) {n : ℕ}
    (N : ValidHist (Y := Y) n) :
    canonicalLR W a b N = compressedLR W a b (lrBlockHist W a b N) :=
  canonicalLR_eq_sum_lrBlockCount W a b N

/-- Quotient likelihood-ratio identity:
$Q_{n,d}^{ab}(M = m) = \left(\frac{1}{n} \sum_{r \in \mathcal{R}_{ab,d}} r \, m_r\right)
P_{n,d}^{ab}(M = m)$. -/
theorem lrQuotientAltDist_eq_mul_lrQuotientNullDist [Fintype Y] [DecidableEq Y]
    {W : X → Y → ℝ} (hpos : HasFullSupport W) (a b : X) {n : ℕ} (i₀ : Fin n)
    (m : ValidHist (Y := lrRange W a b) n) :
    lrQuotientAltDist W a b i₀ m = compressedLR W a b m * lrQuotientNullDist W a b n m := by
  simp only [lrQuotientAltDist_def, lrQuotientNullDist_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun N hN ↦ ?_
  have hNm : lrBlockHist W a b N = m := (Finset.mem_filter.mp hN).2
  rw [altHistDist_eq_canonicalLR_mul_nullHistDist hpos a b i₀ N,
    canonicalLR_eq_compressedLR W a b N, hNm]

/-- **LR-quotient compression, Part (iii) (conditional law identity)**
(Theorem 3.2(iii)): for every quotient realization $m$ and every
histogram $N$ with $M(N) = m$ and $Q_{n,d}^{ab}(M = m) \neq 0$,
$Q_{n,d}^{ab}(N \mid M = m) = P_{n,d}^{ab}(N \mid M = m)$. -/
theorem altHistDist_div_lrQuotientAltDist_eq_nullHistDist_div [Fintype Y] [DecidableEq Y]
    {W : X → Y → ℝ} (hpos : HasFullSupport W) (a b : X) {n : ℕ} (i₀ : Fin n)
    {N : ValidHist (Y := Y) n} {m : ValidHist (Y := lrRange W a b) n}
    (hNm : lrBlockHist W a b N = m) (hQ : lrQuotientAltDist W a b i₀ m ≠ 0) :
    altHistDist W a b i₀ N / lrQuotientAltDist W a b i₀ m =
      nullHistDist W a n N / lrQuotientNullDist W a b n m := by
  have hQ_eq := lrQuotientAltDist_eq_mul_lrQuotientNullDist hpos a b i₀ m
  have hLR_ne : compressedLR W a b m ≠ 0 := fun h0 ↦ hQ (by simp [hQ_eq, h0])
  rw [hQ_eq, altHistDist_eq_canonicalLR_mul_nullHistDist hpos a b i₀ N,
    canonicalLR_eq_compressedLR W a b N, hNm,
    mul_div_mul_left _ _ hLR_ne]

/-- The parameter-free backward Markov kernel $K(m, N) := P_{n,d}^{ab}(N \mid M = m)$ (with
uniform fallback outside the support of $M$) reconstructing the full histogram experiment from
the quotient histogram experiment. -/
noncomputable def lrBackwardKernel [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (W : X → Y → ℝ) (a b : X) (n : ℕ)
    (m : ValidHist (Y := lrRange W a b) n) (N : ValidHist (Y := Y) n) : ℝ :=
  if lrQuotientNullDist W a b n m = 0 then
    if N = tupleToHist (fun _ : Fin n ↦ Classical.arbitrary Y) then 1 else 0
  else if lrBlockHist W a b N = m then
    nullHistDist W a n N / lrQuotientNullDist W a b n m
  else 0

/-- Unfolding formula for `lrBackwardKernel`. -/
lemma lrBackwardKernel_def [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (W : X → Y → ℝ) (a b : X) (n : ℕ)
    (m : ValidHist (Y := lrRange W a b) n) (N : ValidHist (Y := Y) n) :
    lrBackwardKernel W a b n m N =
      if lrQuotientNullDist W a b n m = 0 then
        if N = tupleToHist (fun _ : Fin n ↦ Classical.arbitrary Y) then 1 else 0
      else if lrBlockHist W a b N = m then
        nullHistDist W a n N / lrQuotientNullDist W a b n m
      else 0 :=
  rfl

/-- **LR-quotient compression, Part (iii) (exact Markov experiment equivalence)**
(Theorem 3.2(iii)): the backward kernel `lrBackwardKernel` is a valid
discrete Markov kernel that reconstructs both $P_{n,d}^{ab}$ and $Q_{n,d}^{ab}$ from the quotient
experiment $(P_{n,d}^{ab} \circ M^{-1}, Q_{n,d}^{ab} \circ M^{-1})$. -/
theorem compKernel_lrQuotient_lrBackwardKernel [Fintype Y] [DecidableEq Y] [Nonempty Y]
    {W : X → Y → ℝ} (hW : IsDiscreteMarkovKernel W) (hpos : HasFullSupport W)
    (a b : X) {n : ℕ} (i₀ : Fin n) :
    IsDiscreteMarkovKernel (lrBackwardKernel W a b n) ∧
      (∀ N, ∑ m, lrQuotientNullDist W a b n m * lrBackwardKernel W a b n m N =
        nullHistDist W a n N) ∧
      (∀ N, ∑ m, lrQuotientAltDist W a b i₀ m * lrBackwardKernel W a b n m N =
        altHistDist W a b i₀ N) := by
  have hNull : IsProbDist (nullHistDist W a n) := isProbDist_nullHistDist hW a n
  refine ⟨?_, ?_, ?_⟩
  · rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
    refine ⟨fun m N ↦ ?_, fun m ↦ ?_⟩
    · simp only [lrBackwardKernel_def]
      split_ifs
      · norm_num
      · norm_num
      · exact div_nonneg (hNull.nonneg N)
          (Finset.sum_nonneg fun N' _ ↦ hNull.nonneg N')
      · norm_num
    · by_cases h0 : lrQuotientNullDist W a b n m = 0
      · simp [lrBackwardKernel_def, h0]
      · have hcongr : ∑ N : ValidHist (Y := Y) n, lrBackwardKernel W a b n m N =
            lrQuotientNullDist W a b n m / lrQuotientNullDist W a b n m := by
          simp only [lrBackwardKernel_def, h0, ↓reduceIte]
          rw [lrQuotientNullDist_def, Finset.sum_div, ← Finset.sum_filter]
        rw [hcongr, div_self h0]
  · intro N
    rw [Finset.sum_eq_single (lrBlockHist W a b N)]
    · by_cases h0 : lrQuotientNullDist W a b n (lrBlockHist W a b N) = 0
      · have hN0 : nullHistDist W a n N = 0 := by
          have hle : nullHistDist W a n N ≤ lrQuotientNullDist W a b n (lrBlockHist W a b N) :=
            Finset.single_le_sum (fun N' _ ↦ hNull.nonneg N')
              (Finset.mem_filter.mpr ⟨Finset.mem_univ N, rfl⟩)
          exact le_antisymm (hle.trans h0.le) (hNull.nonneg N)
        simp [h0, hN0]
      · simp [lrBackwardKernel_def, h0, mul_div_cancel₀ _ h0]
    · intro m _ hm
      by_cases h0 : lrQuotientNullDist W a b n m = 0
      · simp [h0]
      · simp [lrBackwardKernel_def, h0, hm.symm]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  · intro N
    rw [Finset.sum_eq_single (lrBlockHist W a b N)]
    · rw [lrQuotientAltDist_eq_mul_lrQuotientNullDist hpos a b i₀ (lrBlockHist W a b N),
        altHistDist_eq_canonicalLR_mul_nullHistDist hpos a b i₀ N,
        canonicalLR_eq_compressedLR W a b N]
      by_cases h0 : lrQuotientNullDist W a b n (lrBlockHist W a b N) = 0
      · have hN0 : nullHistDist W a n N = 0 := by
          have hle : nullHistDist W a n N ≤ lrQuotientNullDist W a b n (lrBlockHist W a b N) :=
            Finset.single_le_sum (fun N' _ ↦ hNull.nonneg N')
              (Finset.mem_filter.mpr ⟨Finset.mem_univ N, rfl⟩)
          exact le_antisymm (hle.trans h0.le) (hNull.nonneg N)
        simp [h0, hN0]
      · simp [lrBackwardKernel_def, h0, mul_assoc, mul_div_cancel₀ _ h0]
    · intro m _ hm
      by_cases h0 : lrQuotientNullDist W a b n m = 0
      · have hQ0 : lrQuotientAltDist W a b i₀ m = 0 := by
          rw [lrQuotientAltDist_eq_mul_lrQuotientNullDist hpos a b i₀ m, h0, mul_zero]
        simp [hQ0]
      · simp [lrBackwardKernel_def, h0, hm.symm]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim

/-- Exact equality of the one-sided privacy curve of the full histogram experiment and the
compressed quotient histogram experiment. -/
theorem oneSidedPrivacyCurve_eq_lrQuotient [Fintype Y] [DecidableEq Y]
    {W : X → Y → ℝ} (hW : IsDiscreteMarkovKernel W) (hpos : HasFullSupport W)
    (a b : X) {n : ℕ} (i₀ : Fin n) (ε : ℝ) :
    oneSidedPrivacyCurve (nullHistDist W a n) (altHistDist W a b i₀) ε =
      oneSidedPrivacyCurve (lrQuotientNullDist W a b n) (lrQuotientAltDist W a b i₀) ε := by
  have hNull : IsProbDist (nullHistDist W a n) := isProbDist_nullHistDist hW a n
  have hQNull : ∀ m, 0 ≤ lrQuotientNullDist W a b n m := fun m ↦
    Finset.sum_nonneg fun N _ ↦ hNull.nonneg N
  rw [oneSidedPrivacyCurve_eq_sum_mul_posPart hNull.nonneg (altHistDist W a b i₀)
      (altHistDist_eq_canonicalLR_mul_nullHistDist hpos a b i₀) ε,
    oneSidedPrivacyCurve_eq_sum_mul_posPart hQNull (lrQuotientAltDist W a b i₀)
      (lrQuotientAltDist_eq_mul_lrQuotientNullDist hpos a b i₀) ε]
  rw [← Finset.sum_fiberwise_of_maps_to (g := lrBlockHist W a b) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [lrQuotientNullDist_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun N hN ↦ ?_
  have hNm : lrBlockHist W a b N = m := (Finset.mem_filter.mp hN).2
  rw [canonicalLR_eq_compressedLR W a b N, hNm]

/-- The pushforward law $\nu_{ab,d} := P_d^a \circ w_{ab,d}^{-1}$ of the pairwise likelihood ratio
$w_{ab,d}$ under the null row $P_d^a = W_d(\cdot \mid a)$, as a probability measure on
$\mathbb{R}$. -/
noncomputable def lrPushforwardMeasure [Fintype Y] (W : X → Y → ℝ)
    (hW : IsDiscreteMarkovKernel W) (a b : X) : Measure ℝ :=
  @Measure.map _ _ (⊤ : MeasurableSpace (Finset.univ : Finset Y)) _
    (fun y : (Finset.univ : Finset Y) ↦ pairwiseLR W a b y.1)
    (finsetWeightMeasure (Finset.univ : Finset Y) (W a)
      (fun y _ ↦ hW.nonneg a y) (hW.sum_eq_one a))

/-- Unfolding formula for `lrPushforwardMeasure`. -/
lemma lrPushforwardMeasure_def [Fintype Y] (W : X → Y → ℝ)
    (hW : IsDiscreteMarkovKernel W) (a b : X) :
    lrPushforwardMeasure W hW a b =
      @Measure.map _ _ (⊤ : MeasurableSpace (Finset.univ : Finset Y)) _
        (fun y : (Finset.univ : Finset Y) ↦ pairwiseLR W a b y.1)
        (finsetWeightMeasure (Finset.univ : Finset Y) (W a)
          (fun y _ ↦ hW.nonneg a y) (hW.sum_eq_one a)) :=
  rfl

/-- `lrPushforwardMeasure W hW a b` is a probability measure on $\mathbb{R}$. -/
scoped instance instIsProbabilityMeasureLrPushforwardMeasure
    [Fintype Y] (W : X → Y → ℝ) (hW : IsDiscreteMarkovKernel W) (a b : X) :
    IsProbabilityMeasure (lrPushforwardMeasure W hW a b) :=
  let _ : MeasurableSpace (Finset.univ : Finset Y) := ⊤
  let _ := @instIsProbabilityMeasureFinsetWeightMeasure Y (Finset.univ : Finset Y) (W a)
    (fun y _ ↦ hW.nonneg a y) (hW.sum_eq_one a)
  ⟨by
    rw [lrPushforwardMeasure_def, Measure.map_apply (measurable_of_finite _) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

/-- Integral of any measurable function $f : \mathbb{R} \to \mathbb{R}$ against
`lrPushforwardMeasure W hW a b` is $\sum_{y \in Y} W(a, y) f(w_{ab}(y))$. -/
theorem integral_lrPushforwardMeasure [Fintype Y] (W : X → Y → ℝ)
    (hW : IsDiscreteMarkovKernel W) (a b : X) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ r, f r ∂(lrPushforwardMeasure W hW a b) = ∑ y : Y, W a y * f (pairwiseLR W a b y) := by
  let _ : MeasurableSpace (Finset.univ : Finset Y) := ⊤
  let _ : DiscreteMeasurableSpace (Finset.univ : Finset Y) := ⟨fun _ ↦ trivial⟩
  rw [lrPushforwardMeasure_def, integral_map AEMeasurable.of_discrete hf.aestronglyMeasurable]
  exact integral_finsetWeightMeasure (Finset.univ : Finset Y) (W a)
    (fun y _ ↦ hW.nonneg a y) (hW.sum_eq_one a) (fun y ↦ f (pairwiseLR W a b y))

/-- The real singleton mass of `lrPushforwardMeasure W hW a b` at $r \in \mathbb{R}$ equals
$\sum_{y \in B_r} W(a, y)$. -/
theorem lrPushforwardMeasure_real_singleton [Fintype Y] (W : X → Y → ℝ)
    (hW : IsDiscreteMarkovKernel W) (a b : X) (r : ℝ) :
    (lrPushforwardMeasure W hW a b).real {r} = ∑ y ∈ lrLevelSet W a b r, W a y := by
  classical
  have hind : (lrPushforwardMeasure W hW a b).real {r} =
      ∫ x, ({r} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) x ∂(lrPushforwardMeasure W hW a b) := by
    rw [integral_indicator (measurableSet_singleton r), setIntegral_const, smul_eq_mul, mul_one]
  rw [hind, integral_lrPushforwardMeasure W hW a b
    (measurable_const.indicator (measurableSet_singleton r))]
  simp only [lrLevelSet_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  split_ifs with hy
  · rw [Set.indicator_of_mem (Set.mem_singleton_iff.mpr hy), mul_one]
  · rw [Set.indicator_of_notMem (mt Set.mem_singleton_iff.mp hy), mul_zero]

/-- Under full support, membership of $r \in \mathbb{R}$ in the likelihood-ratio support
`lrRange W a b` is equivalent to strict positivity of the atom mass
`(lrPushforwardMeasure W hW a b).real {r} > 0`. -/
theorem mem_lrRange_iff_measureReal_singleton_pos [Fintype Y] {W : X → Y → ℝ}
    (hW : IsDiscreteMarkovKernel W) (hpos : HasFullSupport W) (a b : X) (r : ℝ) :
    r ∈ lrRange W a b ↔ 0 < (lrPushforwardMeasure W hW a b).real {r} := by
  rw [mem_lrRange_iff, lrPushforwardMeasure_real_singleton]
  constructor
  · rintro ⟨y, rfl⟩
    exact Finset.sum_pos' (fun z _ ↦ hW.nonneg a z)
      ⟨y, (mem_lrLevelSet_iff W a b _ y).mpr rfl, hpos.apply a y⟩
  · intro hsum
    obtain ⟨y, hy, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum.ne'
    exact ⟨y, (mem_lrLevelSet_iff W a b r y).mp hy⟩

/-- **The correct invariant (quotient experiment isomorphism)** (Corollary 3.3): if two
full-support channels have equal pushforward
likelihood-ratio laws $\nu_{a_1 b_1} = \nu_{a_2 b_2}$, then their likelihood-ratio support sets
are canonically equivalent (`e : lrRange W₁ a₁ b₁ ≃ lrRange W₂ a₂ b₂` preserving values) and
their quotient experiments $(P_{n,d}^{ab} \circ M^{-1}, Q_{n,d}^{ab} \circ M^{-1})$ agree
identically under `e` for every $n \ge 1$. -/
theorem lrQuotient_eq_of_lrPushforwardMeasure_eq
    {X₁ Y₁ X₂ Y₂ : Type*} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]
    {W₁ : X₁ → Y₁ → ℝ} {W₂ : X₂ → Y₂ → ℝ}
    (hW₁ : IsDiscreteMarkovKernel W₁) (hpos₁ : HasFullSupport W₁)
    (hW₂ : IsDiscreteMarkovKernel W₂) (hpos₂ : HasFullSupport W₂)
    (a₁ b₁ : X₁) (a₂ b₂ : X₂)
    (hν : lrPushforwardMeasure W₁ hW₁ a₁ b₁ = lrPushforwardMeasure W₂ hW₂ a₂ b₂) :
    ∃ e : lrRange W₁ a₁ b₁ ≃ lrRange W₂ a₂ b₂,
      (∀ r, (e r : ℝ) = r.1) ∧
      (∀ (n : ℕ) (m : ValidHist (Y := lrRange W₁ a₁ b₁) n),
        lrQuotientNullDist W₁ a₁ b₁ n m =
          lrQuotientNullDist W₂ a₂ b₂ n
            ⟨fun r₂ ↦ m.1 (e.symm r₂),
              (Equiv.sum_comp e.symm (fun r₁ ↦ m.1 r₁)).trans m.2⟩) ∧
      (∀ (n : ℕ) (i₀ : Fin n) (m : ValidHist (Y := lrRange W₁ a₁ b₁) n),
        lrQuotientAltDist W₁ a₁ b₁ i₀ m =
          lrQuotientAltDist W₂ a₂ b₂ i₀
            ⟨fun r₂ ↦ m.1 (e.symm r₂),
              (Equiv.sum_comp e.symm (fun r₁ ↦ m.1 r₁)).trans m.2⟩) := by
  have hmem : ∀ r : ℝ, r ∈ lrRange W₁ a₁ b₁ ↔ r ∈ lrRange W₂ a₂ b₂ := by
    intro r
    rw [mem_lrRange_iff_measureReal_singleton_pos hW₁ hpos₁ a₁ b₁ r,
      mem_lrRange_iff_measureReal_singleton_pos hW₂ hpos₂ a₂ b₂ r, hν]
  let e : lrRange W₁ a₁ b₁ ≃ lrRange W₂ a₂ b₂ :=
    { toFun := fun r ↦ ⟨r.1, (hmem r.1).mp r.2⟩
      invFun := fun r ↦ ⟨r.1, (hmem r.1).mpr r.2⟩
      left_inv := fun r ↦ Subtype.ext rfl
      right_inv := fun r ↦ Subtype.ext rfl }
  have hnull_eq : ∀ (n : ℕ) (m : ValidHist (Y := lrRange W₁ a₁ b₁) n),
      lrQuotientNullDist W₁ a₁ b₁ n m =
        lrQuotientNullDist W₂ a₂ b₂ n
          ⟨fun r₂ ↦ m.1 (e.symm r₂),
            (Equiv.sum_comp e.symm (fun r₁ ↦ m.1 r₁)).trans m.2⟩ := by
    intro n m
    let m₂ : ValidHist (Y := lrRange W₂ a₂ b₂) n :=
      ⟨fun r₂ ↦ m.1 (e.symm r₂), (Equiv.sum_comp e.symm (fun r₁ ↦ m.1 r₁)).trans m.2⟩
    change lrQuotientNullDist W₁ a₁ b₁ n m = lrQuotientNullDist W₂ a₂ b₂ n m₂
    rw [lrQuotientNullDist_eq_nullHistDist_lrQuotientChannel,
      lrQuotientNullDist_eq_nullHistDist_lrQuotientChannel,
      nullHistDist_eq_card_mul_prod_pow, nullHistDist_eq_card_mul_prod_pow]
    congr 1
    · congr 1
      refine Finset.card_bij (fun (u : Fin n → lrRange W₁ a₁ b₁) _ ↦ fun i ↦ e (u i))
        (fun u hu ↦ ?_) (fun u₁ _ u₂ _ h ↦ funext fun i ↦ e.injective (congr_fun h i))
        (fun v hv ↦ ⟨fun i ↦ e.symm (v i), ?_, funext fun i ↦ e.apply_symm_apply (v i)⟩)
      · rw [Finset.mem_filter] at hu ⊢
        refine ⟨Finset.mem_univ _, ValidHist.ext fun r₂ ↦ ?_⟩
        have hu2 := congr_arg (fun N : ValidHist (Y := lrRange W₁ a₁ b₁) n ↦ N.1 (e.symm r₂)) hu.2
        simp only [tupleToHist_apply, histOfTuple_def] at hu2
        simp only [tupleToHist_apply, histOfTuple_def, m₂, ← hu2]
        congr 1
        ext i
        simp [e.eq_symm_apply]
      · rw [Finset.mem_filter] at hv ⊢
        refine ⟨Finset.mem_univ _, ValidHist.ext fun r₁ ↦ ?_⟩
        have hv2 := congr_arg (fun N : ValidHist (Y := lrRange W₂ a₂ b₂) n ↦ N.1 (e r₁)) hv.2
        simp only [tupleToHist_apply, histOfTuple_def, m₂, e.symm_apply_apply] at hv2
        simp only [tupleToHist_apply, histOfTuple_def, ← hv2]
        congr 1
        ext i
        simp [e.symm_apply_eq]
    · refine Fintype.prod_equiv e (fun r₁ ↦ lrQuotientChannel W₁ a₁ b₁ a₁ r₁ ^ m.1 r₁)
        (fun r₂ ↦ lrQuotientChannel W₂ a₂ b₂ a₂ r₂ ^ m₂.1 r₂) fun r₁ ↦ ?_
      have he_val : (e r₁ : ℝ) = r₁.1 := rfl
      have hch : lrQuotientChannel W₂ a₂ b₂ a₂ (e r₁) = lrQuotientChannel W₁ a₁ b₁ a₁ r₁ := by
        simp only [lrQuotientChannel_apply, he_val]
        have h1 := lrPushforwardMeasure_real_singleton W₁ hW₁ a₁ b₁ r₁.1
        have h2 := lrPushforwardMeasure_real_singleton W₂ hW₂ a₂ b₂ r₁.1
        rw [← h1, ← h2, hν]
      have hm2 : m₂.1 (e r₁) = m.1 r₁ := by simp [m₂]
      rw [hch, hm2]
  refine ⟨e, fun _ ↦ rfl, hnull_eq, fun n i₀ m ↦ ?_⟩
  let m₂ : ValidHist (Y := lrRange W₂ a₂ b₂) n :=
    ⟨fun r₂ ↦ m.1 (e.symm r₂), (Equiv.sum_comp e.symm (fun r₁ ↦ m.1 r₁)).trans m.2⟩
  change lrQuotientAltDist W₁ a₁ b₁ i₀ m = lrQuotientAltDist W₂ a₂ b₂ i₀ m₂
  rw [lrQuotientAltDist_eq_mul_lrQuotientNullDist hpos₁ a₁ b₁ i₀ m,
    lrQuotientAltDist_eq_mul_lrQuotientNullDist hpos₂ a₂ b₂ i₀ m₂]
  have hcomp : compressedLR W₁ a₁ b₁ m = compressedLR W₂ a₂ b₂ m₂ := by
    simp only [compressedLR_def]
    congr 1
    exact Fintype.sum_equiv e (fun r₁ ↦ r₁.1 * (m.1 r₁ : ℝ))
      (fun r₂ ↦ r₂.1 * (m₂.1 r₂ : ℝ)) fun r₁ ↦ by simp [e, m₂]
  rw [hcomp, hnull_eq n m]

/-- The pairwise chi-square divergence equals $\int (r - 1)^2 \, \nu_{ab,d}(\mathrm{d}r)$. -/
theorem integral_sq_sub_one_lrPushforwardMeasure [Fintype Y] {W : X → Y → ℝ}
    (hW : IsDiscreteMarkovKernel W) (hpos : HasFullSupport W) (a b : X) :
    ∫ r, (r - 1) ^ 2 ∂(lrPushforwardMeasure W hW a b) = pairwiseChiSq W a b := by
  rw [integral_lrPushforwardMeasure W hW a b (by fun_prop),
    pairwiseChiSq_eq_sum_mul_sq_sub_one hpos a b]

/-- Under $P_{n,d}^{ab}$, the expectation of any function $g(L_{n,d}^{ab}(N))$ of the canonical
likelihood ratio equals the $n$-fold product expectation under $\nu_{ab,d}^{\otimes n}$:
$\sum_{N} P_{n,d}^{ab}(N) g(L_{n,d}^{ab}(N)) = \int g\left(\frac{1}{n}\sum_{i=1}^n r_i\right)
\mathrm{d}\nu_{ab,d}^{\otimes n}(r)$. -/
theorem sum_nullHistDist_mul_comp_canonicalLR_eq_integral_sampleMeasure
    [Fintype Y] [DecidableEq Y] {W : X → Y → ℝ}
    (hW : IsDiscreteMarkovKernel W) (a b : X) (n : ℕ)
    {g : ℝ → ℝ} (hg : Measurable g) :
    ∑ N : ValidHist (Y := Y) n, nullHistDist W a n N * g (canonicalLR W a b N) =
      ∫ r : Fin n → ℝ, g ((1 / (n : ℝ)) * ∑ i : Fin n, r i)
        ∂(sampleMeasure (lrPushforwardMeasure W hW a b) n) := by
  have hsum_tuple :
      ∑ N : ValidHist (Y := Y) n, nullHistDist W a n N * g (canonicalLR W a b N) =
        ∑ y : Fin n → Y, nullTupleDist W a n y *
          g ((1 / (n : ℝ)) * ∑ i : Fin n, pairwiseLR W a b (y i)) := by
    simp only [nullHistDist_def, Finset.sum_mul]
    rw [← Finset.sum_fiberwise_of_maps_to (g := tupleToHist) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun N _ ↦ Finset.sum_congr rfl fun y hy ↦ ?_
    rw [← (Finset.mem_filter.mp hy).2, canonicalLR_tupleToHist]
  rw [hsum_tuple]
  let _ : MeasurableSpace (Finset.univ : Finset Y) := ⊤
  let _ : MeasurableSingletonClass (Finset.univ : Finset Y) := ⟨fun _ ↦ trivial⟩
  let _ : DiscreteMeasurableSpace (Finset.univ : Finset Y) := ⟨fun _ ↦ trivial⟩
  let μ₀ : @Measure (Finset.univ : Finset Y) ⊤ :=
    finsetWeightMeasure (Finset.univ : Finset Y) (W a)
      (fun y _ ↦ hW.nonneg a y) (hW.sum_eq_one a)
  have hmap_pi :
      sampleMeasure (lrPushforwardMeasure W hW a b) n =
        Measure.map (fun y : Fin n → (Finset.univ : Finset Y) ↦
          fun i : Fin n ↦ pairwiseLR W a b (y i).1) (sampleMeasure μ₀ n) := by
    simp only [sampleMeasure_def, lrPushforwardMeasure_def]
    exact (Measure.pi_map_pi fun _ ↦ AEMeasurable.of_discrete).symm
  have hmeas_avg : Measurable (fun r : Fin n → ℝ ↦ (1 / (n : ℝ)) * ∑ i : Fin n, r i) := by
    fun_prop
  have hint := integral_map
    (φ := fun y : Fin n → (Finset.univ : Finset Y) ↦ fun i : Fin n ↦ pairwiseLR W a b (y i).1)
    (f := fun r : Fin n → ℝ ↦ g ((1 / (n : ℝ)) * ∑ i : Fin n, r i))
    (μ := sampleMeasure μ₀ n) AEMeasurable.of_discrete (hg.comp hmeas_avg).aestronglyMeasurable
  have hfin_int :
      ∫ y : Fin n → (Finset.univ : Finset Y),
          g ((1 / (n : ℝ)) * ∑ i : Fin n, pairwiseLR W a b (y i).1) ∂(sampleMeasure μ₀ n) =
        ∑ y : Fin n → (Finset.univ : Finset Y),
          (sampleMeasure μ₀ n).real {y} •
            g ((1 / (n : ℝ)) * ∑ i : Fin n, pairwiseLR W a b (y i).1) :=
    MeasureTheory.integral_fintype Integrable.of_finite
  rw [hmap_pi, hint, hfin_int]
  refine Fintype.sum_bijective
    (fun (y : Fin n → Y) (i : Fin n) ↦ (⟨y i, Finset.mem_univ _⟩ : (Finset.univ : Finset Y)))
    ⟨fun y₁ y₂ h ↦ funext fun i ↦ congr_arg Subtype.val (congr_fun h i),
      fun y ↦ ⟨fun i ↦ (y i).1, rfl⟩⟩ _ _ fun y ↦ ?_
  rw [smul_eq_mul, sampleMeasure_real_singleton]
  congr 1
  simp only [nullTupleDist_def, μ₀, measureReal_def, finsetWeightMeasure_apply_singleton]
  exact Finset.prod_congr rfl fun i _ ↦ (ENNReal.toReal_ofReal (hW.nonneg a _)).symm

/-- **The correct invariant** (Corollary 3.3): for the canonical
neighboring pair $(a, b)$, the exact one-sided shuffled privacy curve $\delta_{Q_{n,d}^{ab} \|
P_{n,d}^{ab}}(\varepsilon)$ depends only on the pushforward likelihood-ratio law
$\nu_{ab,d} = P_d^a \circ w_{ab,d}^{-1}$ on $[e^{-\varepsilon_0}, e^{\varepsilon_0}]$. In
particular, any two channels (even on different alphabet sizes $d_1, d_2$) with equal pushforward
likelihood-ratio laws have identical one-sided privacy curves for every $n \ge 1$ and
$\varepsilon$. -/
theorem oneSidedPrivacyCurve_eq_of_lrPushforwardMeasure_eq
    {X₁ Y₁ X₂ Y₂ : Type*} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]
    {W₁ : X₁ → Y₁ → ℝ} {W₂ : X₂ → Y₂ → ℝ}
    (hW₁ : IsDiscreteMarkovKernel W₁) (hpos₁ : HasFullSupport W₁)
    (hW₂ : IsDiscreteMarkovKernel W₂) (hpos₂ : HasFullSupport W₂)
    (a₁ b₁ : X₁) (a₂ b₂ : X₂)
    (hν : lrPushforwardMeasure W₁ hW₁ a₁ b₁ = lrPushforwardMeasure W₂ hW₂ a₂ b₂)
    {n : ℕ} (i₀ : Fin n) (ε : ℝ) :
    oneSidedPrivacyCurve (nullHistDist W₁ a₁ n) (altHistDist W₁ a₁ b₁ i₀) ε =
      oneSidedPrivacyCurve (nullHistDist W₂ a₂ n) (altHistDist W₂ a₂ b₂ i₀) ε := by
  have hNull₁ : IsProbDist (nullHistDist W₁ a₁ n) := isProbDist_nullHistDist hW₁ a₁ n
  have hNull₂ : IsProbDist (nullHistDist W₂ a₂ n) := isProbDist_nullHistDist hW₂ a₂ n
  rw [oneSidedPrivacyCurve_eq_sum_mul_posPart hNull₁.nonneg (altHistDist W₁ a₁ b₁ i₀)
      (altHistDist_eq_canonicalLR_mul_nullHistDist hpos₁ a₁ b₁ i₀) ε,
    oneSidedPrivacyCurve_eq_sum_mul_posPart hNull₂.nonneg (altHistDist W₂ a₂ b₂ i₀)
      (altHistDist_eq_canonicalLR_mul_nullHistDist hpos₂ a₂ b₂ i₀) ε,
    sum_nullHistDist_mul_comp_canonicalLR_eq_integral_sampleMeasure hW₁ a₁ b₁ n
      (g := fun u ↦ max (u - Real.exp ε) 0) (by fun_prop),
    sum_nullHistDist_mul_comp_canonicalLR_eq_integral_sampleMeasure hW₂ a₂ b₂ n
      (g := fun u ↦ max (u - Real.exp ε) 0) (by fun_prop),
    hν]

/-- **The correct invariant (two-sided privacy curve)** (Corollary 3.3): any two channels with
equal pushforward likelihood-ratio laws
$\nu_{a_1 b_1} = \nu_{a_2 b_2}$ have identical reverse and two-sided shuffled privacy curves for
every $n \ge 1$ and $\varepsilon$. -/
theorem twoSidedPrivacyCurve_eq_of_lrPushforwardMeasure_eq
    {X₁ Y₁ X₂ Y₂ : Type*} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]
    {W₁ : X₁ → Y₁ → ℝ} {W₂ : X₂ → Y₂ → ℝ}
    (hW₁ : IsDiscreteMarkovKernel W₁) (hpos₁ : HasFullSupport W₁)
    (hW₂ : IsDiscreteMarkovKernel W₂) (hpos₂ : HasFullSupport W₂)
    (a₁ b₁ : X₁) (a₂ b₂ : X₂)
    (hν : lrPushforwardMeasure W₁ hW₁ a₁ b₁ = lrPushforwardMeasure W₂ hW₂ a₂ b₂)
    {n : ℕ} (i₀ : Fin n) (ε : ℝ) :
    twoSidedPrivacyCurve (nullHistDist W₁ a₁ n) (altHistDist W₁ a₁ b₁ i₀) ε =
      twoSidedPrivacyCurve (nullHistDist W₂ a₂ n) (altHistDist W₂ a₂ b₂ i₀) ε := by
  have hNull₁ : IsProbDist (nullHistDist W₁ a₁ n) := isProbDist_nullHistDist hW₁ a₁ n
  have hNull₂ : IsProbDist (nullHistDist W₂ a₂ n) := isProbDist_nullHistDist hW₂ a₂ n
  rw [twoSidedPrivacyCurve_def, twoSidedPrivacyCurve_def,
    oneSidedPrivacyCurve_eq_of_lrPushforwardMeasure_eq hW₁ hpos₁ hW₂ hpos₂ a₁ b₁ a₂ b₂ hν i₀ ε]
  congr 1
  rw [revOneSidedPrivacyCurve_eq_sum_mul_posPart hNull₁.nonneg (altHistDist W₁ a₁ b₁ i₀)
      (altHistDist_eq_canonicalLR_mul_nullHistDist hpos₁ a₁ b₁ i₀) ε,
    revOneSidedPrivacyCurve_eq_sum_mul_posPart hNull₂.nonneg (altHistDist W₂ a₂ b₂ i₀)
      (altHistDist_eq_canonicalLR_mul_nullHistDist hpos₂ a₂ b₂ i₀) ε,
    sum_nullHistDist_mul_comp_canonicalLR_eq_integral_sampleMeasure hW₁ a₁ b₁ n
      (g := fun u ↦ max (1 - Real.exp ε * u) 0) (by fun_prop),
    sum_nullHistDist_mul_comp_canonicalLR_eq_integral_sampleMeasure hW₂ a₂ b₂ n
      (g := fun u ↦ max (1 - Real.exp ε * u) 0) (by fun_prop),
    hν]

end LRQuotientCompression

end Papers.arxiv_2603_18080
