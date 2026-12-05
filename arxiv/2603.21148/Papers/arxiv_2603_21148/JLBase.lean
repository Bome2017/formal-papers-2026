module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Krauthgamer, Nir Petruschka, "Fast
   Nearest Neighbor Search for $\ell_p$ Metrics", arXiv:2603.21148 (v1),
   https://arxiv.org/abs/2603.21148. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_21148.Defs
public import Papers.arxiv_2603_21148.DataStructure
public import PaperLib.Probability.Concentration.JohnsonLindenstrauss
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Johnson--Lindenstrauss Grid $(2, r)$-ANN Base Structure for $\ell_2^d$

This module constructs a self-contained randomized $(2, r)$-Approximate Near Neighbor data
structure for $\ell_2^d$ ($d \ge 1$, $r > 0$) on `ConcreteANN.jlGrid` under standard Lean axioms,
combining Gaussian Johnson--Lindenstrauss projection with a lattice-ball lookup table in
$\mathbb{R}^k$:

1. Target projection dimension `jlDim m` of order $O(\log m)$ and row-truncation marginal
   `truncateRows`, which preserves `ProbabilityTheory.jlGaussianMatrixMeasure` so a single ambient
   probability space of row cap `kMax` serves all datasets of size $m$ with `jlDim m ≤ kMax`.
2. An exponential-moment bound showing that any Euclidean ball of radius $26\sqrt{k}$ in
   $\mathbb{R}^k$ contains at most $140^k$ integer lattice points, yielding polynomial size
   $O(m^{120})$ when $k = \mathrm{jlDim}(m)$.
3. The concrete builder `buildJLANN` on `ConcreteANN.jlGrid`, its measurability and $(2, r)$-ANN
   correctness theorem `isMeasurableRandomizedANN_buildJLANN`, and worst-case deterministic
   complexity bounds on space, preprocessing time, and query time independent of `kMax`, `r`, and
   the random draw `G`.

## Main declarations

* `Papers.arxiv_2603_21148.jlDim`: target Johnson--Lindenstrauss dimension.
* `Papers.arxiv_2603_21148.truncateRows`,
  `Papers.arxiv_2603_21148.measurePreserving_truncateRows`: row truncation and its
  measure-preserving marginal property.
* `Papers.arxiv_2603_21148.latticeBall`, `Papers.arxiv_2603_21148.card_latticeBall_le`:
  integer lattice points in a Euclidean ball and exponential-moment counting bound.
* `Papers.arxiv_2603_21148.buildJLANN`: concrete JL + lattice-ball $(2, r)$-ANN builder.
* `Papers.arxiv_2603_21148.isMeasurableRandomizedANN_buildJLANN`: measurability and $2/3$-success
  correctness of `buildJLANN`.
* `Papers.arxiv_2603_21148.jlSpaceExp`, `Papers.arxiv_2603_21148.jlSpaceConst`,
  `Papers.arxiv_2603_21148.jlQueryConst`: absolute complexity constants.
* `Papers.arxiv_2603_21148.space_buildJLANN_le`,
  `Papers.arxiv_2603_21148.preprocTime_buildJLANN_le`,
  `Papers.arxiv_2603_21148.queryTime_buildJLANN_le`: worst-case deterministic resource bounds.

## Source correspondence

* Euclidean base $(2, r)$-ANN structure (`ANN.tex:153-154`, `ANN.tex:181`, `ANN.tex:208-210`):
  `buildJLANN`, `isMeasurableRandomizedANN_buildJLANN`, `space_buildJLANN_le`,
  `preprocTime_buildJLANN_le`, `queryTime_buildJLANN_le`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_21148

open scoped ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory

/-- Scoped `Fact` instance witnessing `1 ≤ ENNReal.ofReal 2`, activating the normed-space
structure on `LpSpace 2 d`. -/
scoped instance instFactOneLeOfRealTwo : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) :=
  fact_one_le_ofReal (by norm_num)

/-! ### 1. Target JL Dimension and Row-Truncation Marginal -/

/-- Target Johnson--Lindenstrauss projection dimension $k = \max(1, \lceil 24 \ln(6m) \rceil)$
for a dataset of size $m$. -/
noncomputable def jlDim (m : ℕ) : ℕ :=
  max 1 (Nat.ceil (24 * Real.log (6 * (m : ℝ))))

theorem jlDim_def (m : ℕ) :
    jlDim m = max 1 (Nat.ceil (24 * Real.log (6 * (m : ℝ)))) := by
  rfl

/-- The target JL dimension is always at least $1$. -/
theorem jlDim_pos (m : ℕ) : 1 ≤ jlDim m := by
  rw [jlDim_def]
  exact le_max_left _ _

/-- The target JL dimension is monotone on positive dataset sizes. -/
theorem jlDim_mono {m₁ m₂ : ℕ} (h1 : 1 ≤ m₁) (h : m₁ ≤ m₂) : jlDim m₁ ≤ jlDim m₂ := by
  rw [jlDim_def, jlDim_def]
  refine max_le_max_left 1 (Nat.ceil_mono ?_)
  have hpos : (0 : ℝ) < 6 * (m₁ : ℝ) := by positivity
  have hle : (6 * (m₁ : ℝ)) ≤ 6 * (m₂ : ℝ) := by gcongr
  exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos hle) (by norm_num)

/-- For $m \ge 1$, the target JL dimension satisfies $24 \ln(6m) \le \mathrm{jlDim}(m)$. -/
theorem jlDim_ge_log {m : ℕ} (_hm : 1 ≤ m) :
    24 * Real.log (6 * (m : ℝ)) ≤ (jlDim m : ℝ) := by
  rw [jlDim_def]
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))

/-- Logarithmic upper bound $\mathrm{jlDim}(m) \le 24(\lfloor \log_2 m \rfloor + 1) + 50$ for
$m \ge 1$. -/
theorem jlDim_le {m : ℕ} (hm : 1 ≤ m) :
    jlDim m ≤ 24 * (Nat.log 2 m + 1) + 50 := by
  rw [jlDim_def]
  refine max_le (by omega) ?_
  rw [Nat.ceil_le]
  have hm_lt : (m : ℝ) < (2 : ℝ) ^ (Nat.log 2 m + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) m
  have h6m_pos : (0 : ℝ) < 6 * (m : ℝ) := by positivity
  have hexp1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hlog2 : Real.log 2 ≤ 1 :=
    (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 2)).mpr (by linarith)
  have hlog6 : Real.log 6 ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 6)]
    have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  have hlog_bound : Real.log (6 * (m : ℝ)) ≤ (Nat.log 2 m + 1 : ℝ) + 2 := by
    calc
      Real.log (6 * (m : ℝ))
          ≤ Real.log (6 * (2 : ℝ) ^ (Nat.log 2 m + 1)) :=
            Real.log_le_log h6m_pos (by linarith)
      _ = Real.log 6 + ((Nat.log 2 m + 1 : ℕ) : ℝ) * Real.log 2 := by
            rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      _ ≤ 2 + ((Nat.log 2 m + 1 : ℕ) : ℝ) * 1 := by gcongr
      _ = (Nat.log 2 m + 1 : ℝ) + 2 := by push_cast; ring
  push_cast
  linarith

/-- Extract the first `k` rows of a `kMax × d` matrix. -/
def truncateRows {k kMax d : ℕ} (hk : k ≤ kMax) (G : Fin kMax → Fin d → ℝ) :
    Fin k → Fin d → ℝ :=
  fun i ↦ G (Fin.castLE hk i)

theorem truncateRows_def {k kMax d : ℕ} (hk : k ≤ kMax) (G : Fin kMax → Fin d → ℝ) :
    truncateRows hk G = fun i ↦ G (Fin.castLE hk i) := by
  rfl

@[simp]
theorem truncateRows_apply {k kMax d : ℕ} (hk : k ≤ kMax) (G : Fin kMax → Fin d → ℝ)
    (i : Fin k) : truncateRows hk G i = G (Fin.castLE hk i) := by
  rfl

/-- Row truncation is measurable on the product space of matrices. -/
theorem measurable_truncateRows {k kMax d : ℕ} (hk : k ≤ kMax) :
    Measurable (truncateRows (d := d) hk) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (Fin.castLE hk i)

/-- Row truncation pushes the `kMax × d` i.i.d. standard Gaussian matrix measure forward to the
`k × d` i.i.d. standard Gaussian matrix measure. -/
theorem measurePreserving_truncateRows {k kMax d : ℕ} (hk : k ≤ kMax) :
    MeasurePreserving (truncateRows hk) (jlGaussianMatrixMeasure kMax d)
      (jlGaussianMatrixMeasure k d) := by
  refine ⟨measurable_truncateRows hk, ?_⟩
  let μRow : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal (0 : ℝ) 1
  have hmap_eq :
      (jlGaussianMatrixMeasure kMax d).map (truncateRows hk) =
        Measure.pi fun _ : Fin k ↦ μRow := by
    symm
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.map_apply (measurable_truncateRows hk) (MeasurableSet.univ_pi hs),
      jlGaussianMatrixMeasure_def]
    let s' : Fin kMax → Set (Fin d → ℝ) :=
      fun j ↦ if hj : j.val < k then s ⟨j.val, hj⟩ else Set.univ
    have hpre : truncateRows hk ⁻¹' Set.univ.pi s = Set.univ.pi s' := by
      ext G
      simp only [Set.mem_preimage, Set.mem_univ_pi, truncateRows_apply]
      constructor
      · intro hG j
        dsimp only [s']
        split_ifs with hj
        · exact hG ⟨j.val, hj⟩
        · exact Set.mem_univ _
      · intro hG i
        simpa only [s', Fin.val_castLE, i.isLt, ↓reduceDIte, Fin.eta] using hG (Fin.castLE hk i)
    rw [hpre]
    change (Measure.pi fun _ : Fin kMax ↦ μRow) (Set.univ.pi s') = ∏ i : Fin k, μRow (s i)
    rw [Measure.pi_pi,
      ← Finset.prod_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hk)))]
    · rw [Finset.prod_image (fun a _ b _ hab ↦ Fin.castLE_injective hk hab)]
      exact Finset.prod_congr rfl fun i _ ↦ by simp [s', i.isLt]
    · intro j _ hj
      have hnot : ¬ j.val < k := fun hlt ↦
        hj (Finset.mem_image.mpr ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [s', hnot]
  rw [hmap_eq, jlGaussianMatrixMeasure_def]

/-! ### 2. Exponential-Moment Lattice-Point Bound in $\mathbb{R}^k$ -/

private theorem sum_range_exp_neg_mul_sq_le {lam : ℝ} (hlam : 0 < lam) (N : ℕ) :
    ∑ k ∈ Finset.range N, Real.exp (-lam * ((k + 1 : ℕ) : ℝ) ^ 2) ≤
      Real.sqrt (Real.pi / lam) / 2 := by
  have hint_all : Integrable (fun t : ℝ ↦ Real.exp (-lam * t ^ 2)) volume :=
    integrable_exp_neg_mul_sq hlam
  have hstep :
      ∀ k : ℕ, Real.exp (-lam * ((k + 1 : ℕ) : ℝ) ^ 2) ≤
        ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), Real.exp (-lam * t ^ 2) := by
    intro k
    have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hconst :
        ∫ _t in (k : ℝ)..((k + 1 : ℕ) : ℝ), Real.exp (-lam * ((k + 1 : ℕ) : ℝ) ^ 2) =
          Real.exp (-lam * ((k + 1 : ℕ) : ℝ) ^ 2) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
    rw [← hconst]
    refine intervalIntegral.integral_mono_on hle intervalIntegrable_const
      hint_all.intervalIntegrable fun t ht ↦ Real.exp_le_exp.mpr ?_
    have ht0 : 0 ≤ t := (Nat.cast_nonneg k).trans ht.1
    have hsq : t ^ 2 ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by nlinarith [ht.2]
    nlinarith
  calc
    ∑ k ∈ Finset.range N, Real.exp (-lam * ((k + 1 : ℕ) : ℝ) ^ 2)
        ≤ ∑ k ∈ Finset.range N, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), Real.exp (-lam * t ^ 2) :=
          Finset.sum_le_sum fun k _ ↦ hstep k
    _ = ∫ t in ((0 : ℕ) : ℝ)..(N : ℝ), Real.exp (-lam * t ^ 2) :=
          intervalIntegral.sum_integral_adjacent_intervals fun _ _ ↦ hint_all.intervalIntegrable
    _ = ∫ t in Set.Ioc (0 : ℝ) (N : ℝ), Real.exp (-lam * t ^ 2) := by
          rw [Nat.cast_zero, intervalIntegral.integral_of_le (Nat.cast_nonneg N)]
    _ ≤ ∫ t in Set.Ioi (0 : ℝ), Real.exp (-lam * t ^ 2) :=
          setIntegral_mono_set hint_all.integrableOn
            (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
            (Filter.Eventually.of_forall fun _ ht ↦ ht.1)
    _ = Real.sqrt (Real.pi / lam) / 2 := integral_gaussian_Ioi lam

private theorem sum_tail_exp_le {lam : ℝ} (hlam : 0 < lam) {u : ℝ} {S : Finset ℤ}
    (f : ℤ → ℕ) (hf_inj : Set.InjOn f (S : Set ℤ))
    (hterm : ∀ m ∈ S, Real.exp (-lam * ((m : ℝ) - u) ^ 2) ≤
      Real.exp (-lam * ((f m + 1 : ℕ) : ℝ) ^ 2)) :
    ∑ m ∈ S, Real.exp (-lam * ((m : ℝ) - u) ^ 2) ≤ Real.sqrt (Real.pi / lam) / 2 := by
  let N : ℕ := (S.image f).sup id + 1
  calc
    ∑ m ∈ S, Real.exp (-lam * ((m : ℝ) - u) ^ 2)
        ≤ ∑ m ∈ S, Real.exp (-lam * ((f m + 1 : ℕ) : ℝ) ^ 2) := Finset.sum_le_sum hterm
    _ = ∑ k ∈ S.image f, Real.exp (-lam * ((k + 1 : ℕ) : ℝ) ^ 2) :=
          (Finset.sum_image (f := fun k : ℕ ↦ Real.exp (-lam * ((k + 1 : ℕ) : ℝ) ^ 2))
            (fun a ha b hb hab ↦ hf_inj ha hb hab)).symm
    _ ≤ ∑ k ∈ Finset.range N, Real.exp (-lam * ((k + 1 : ℕ) : ℝ) ^ 2) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ (Real.exp_pos _).le
          intro k hk
          rw [Finset.mem_range]
          have hle : k ≤ (S.image f).sup id := Finset.le_sup (f := id) hk
          omega
    _ ≤ Real.sqrt (Real.pi / lam) / 2 := sum_range_exp_neg_mul_sq_le hlam N

private theorem sum_exp_neg_mul_sq_le {lam : ℝ} (hlam : 0 < lam) (u : ℝ) (I : Finset ℤ) :
    ∑ m ∈ I, Real.exp (-lam * ((m : ℝ) - u) ^ 2) ≤ 2 + Real.sqrt (Real.pi / lam) := by
  let fl : ℤ := Int.floor u
  let I0 : Finset ℤ := I.filter fun m ↦ m = fl ∨ m = fl + 1
  let Ipos : Finset ℤ := I.filter fun m ↦ fl + 2 ≤ m
  let Ineg : Finset ℤ := I.filter fun m ↦ m ≤ fl - 1
  have hdisj_pn : Disjoint Ipos Ineg :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hdisj_0 : Disjoint I0 (Ipos ∪ Ineg) := by
    refine Finset.disjoint_left.mpr fun m hm0 hmpn ↦ ?_
    have h0 := (Finset.mem_filter.mp hm0).2
    rcases Finset.mem_union.mp hmpn with hp | hn
    · have := (Finset.mem_filter.mp hp).2; omega
    · have := (Finset.mem_filter.mp hn).2; omega
  have hcover : I = I0 ∪ (Ipos ∪ Ineg) := by
    ext m
    simp only [Finset.mem_union, Finset.mem_filter, I0, Ipos, Ineg]
    constructor
    · intro hm
      by_cases h1 : m = fl ∨ m = fl + 1
      · exact Or.inl ⟨hm, h1⟩
      · by_cases h2 : fl + 2 ≤ m
        · exact Or.inr (Or.inl ⟨hm, h2⟩)
        · exact Or.inr (Or.inr ⟨hm, by omega⟩)
    · rintro (⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩) <;> exact hm
  have hI0 : ∑ m ∈ I0, Real.exp (-lam * ((m : ℝ) - u) ^ 2) ≤ 2 := by
    have hsub : I0 ⊆ {fl, fl + 1} := fun m hm ↦ by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using (Finset.mem_filter.mp hm).2
    have hcard : I0.card ≤ 2 := (Finset.card_le_card hsub).trans Finset.card_le_two
    calc
      ∑ m ∈ I0, Real.exp (-lam * ((m : ℝ) - u) ^ 2)
          ≤ ∑ _m ∈ I0, (1 : ℝ) :=
            Finset.sum_le_sum fun m _ ↦
              Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ((m : ℝ) - u)])
      _ = (I0.card : ℝ) := by simp
      _ ≤ 2 := by exact_mod_cast hcard
  have hIpos : ∑ m ∈ Ipos, Real.exp (-lam * ((m : ℝ) - u) ^ 2) ≤
      Real.sqrt (Real.pi / lam) / 2 := by
    refine sum_tail_exp_le hlam (fun m ↦ (m - fl - 2).toNat) ?_ ?_
    · intro a ha b hb hab
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      dsimp only at hab; omega
    · intro m hm
      have hm' : fl + 2 ≤ m := (Finset.mem_filter.mp hm).2
      have hu_lt : u < (fl : ℝ) + 1 := Int.lt_floor_add_one u
      have h1 : (((m - fl - 2).toNat : ℤ) : ℝ) = (m : ℝ) - (fl : ℝ) - 2 := by
        exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ m - fl - 2)
      rw [Int.cast_natCast] at h1
      have hle : (((m - fl - 2).toNat + 1 : ℕ) : ℝ) ≤ (m : ℝ) - u := by push_cast; linarith
      have hpos : 0 ≤ (((m - fl - 2).toNat + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hsq : (((m - fl - 2).toNat + 1 : ℕ) : ℝ) ^ 2 ≤ ((m : ℝ) - u) ^ 2 := by nlinarith
      refine Real.exp_le_exp.mpr ?_
      nlinarith
  have hIneg : ∑ m ∈ Ineg, Real.exp (-lam * ((m : ℝ) - u) ^ 2) ≤
      Real.sqrt (Real.pi / lam) / 2 := by
    refine sum_tail_exp_le hlam (fun m ↦ (fl - 1 - m).toNat) ?_ ?_
    · intro a ha b hb hab
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      dsimp only at hab; omega
    · intro m hm
      have hm' : m ≤ fl - 1 := (Finset.mem_filter.mp hm).2
      have hfl_le : (fl : ℝ) ≤ u := Int.floor_le u
      have h1 : (((fl - 1 - m).toNat : ℤ) : ℝ) = (fl : ℝ) - 1 - (m : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ fl - 1 - m)
      rw [Int.cast_natCast] at h1
      have hle : (((fl - 1 - m).toNat + 1 : ℕ) : ℝ) ≤ u - (m : ℝ) := by push_cast; linarith
      have hpos : 0 ≤ (((fl - 1 - m).toNat + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hsq : (((fl - 1 - m).toNat + 1 : ℕ) : ℝ) ^ 2 ≤ ((m : ℝ) - u) ^ 2 := by nlinarith
      refine Real.exp_le_exp.mpr ?_
      nlinarith
  rw [hcover, Finset.sum_union hdisj_0, Finset.sum_union hdisj_pn]
  linarith

/-- The finite set of integer lattice points $z \in \mathbb{Z}^k$ within Euclidean distance $R$ of
$y \in \mathbb{R}^k$. -/
noncomputable def latticeBall (k : ℕ) (y : Fin k → ℝ) (R : ℝ) : Finset (Fin k → ℤ) :=
  let M : ℤ := (Nat.ceil R + 1 : ℕ)
  (Fintype.piFinset fun i : Fin k ↦ Finset.Icc (Int.floor (y i) - M) (Int.ceil (y i) + M)).filter
    fun z ↦ ∑ i : Fin k, ((z i : ℝ) - y i) ^ 2 ≤ R ^ 2

theorem latticeBall_def (k : ℕ) (y : Fin k → ℝ) (R : ℝ) :
    latticeBall k y R =
      let M : ℤ := (Nat.ceil R + 1 : ℕ)
      (Fintype.piFinset fun i : Fin k ↦
        Finset.Icc (Int.floor (y i) - M) (Int.ceil (y i) + M)).filter
        fun z ↦ ∑ i : Fin k, ((z i : ℝ) - y i) ^ 2 ≤ R ^ 2 := by
  rfl

/-- For $R \ge 0$, an integer lattice point $z \in \mathbb{Z}^k$ lies in `latticeBall k y R` if and
only if $\sum_{i=1}^k (z_i - y_i)^2 \le R^2$. -/
theorem mem_latticeBall_iff {k : ℕ} {y : Fin k → ℝ} {R : ℝ} (hR : 0 ≤ R) {z : Fin k → ℤ} :
    z ∈ latticeBall k y R ↔ ∑ i : Fin k, ((z i : ℝ) - y i) ^ 2 ≤ R ^ 2 := by
  rw [latticeBall_def]
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, and_iff_right_iff_imp]
  intro hsum i
  have hsq : ((z i : ℝ) - y i) ^ 2 ≤ R ^ 2 :=
    (Finset.single_le_sum (f := fun j ↦ ((z j : ℝ) - y j) ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans hsum
  have habs : |(z i : ℝ) - y i| ≤ R := by
    nlinarith [abs_nonneg ((z i : ℝ) - y i), sq_abs ((z i : ℝ) - y i)]
  have hRceil : R ≤ (Nat.ceil R : ℝ) := Nat.le_ceil R
  have hfl : (Int.floor (y i) : ℝ) ≤ y i := Int.floor_le (y i)
  have hcl : y i ≤ (Int.ceil (y i) : ℝ) := Int.le_ceil (y i)
  constructor
  · exact (Int.cast_le (R := ℝ)).mp (by push_cast; linarith [(abs_le.mp habs).1])
  · exact (Int.cast_le (R := ℝ)).mp (by push_cast; linarith [(abs_le.mp habs).2])

/-- Exponential-moment lattice point counting bound: any Euclidean ball of radius $26\sqrt{k}$ in
$\mathbb{R}^k$ contains at most $140^k$ integer lattice points. -/
theorem card_latticeBall_le (k : ℕ) (y : Fin k → ℝ) :
    (latticeBall k y (26 * Real.sqrt (k : ℝ))).card ≤ 140 ^ k := by
  let R : ℝ := 26 * Real.sqrt (k : ℝ)
  let M : ℤ := (Nat.ceil R + 1 : ℕ)
  let box : Fin k → Finset ℤ :=
    fun i ↦ Finset.Icc (Int.floor (y i) - M) (Int.ceil (y i) + M)
  let lam : ℝ := 1 / 676
  have hlam : 0 < lam := by norm_num [lam]
  have hRsq : R ^ 2 = 676 * (k : ℝ) := by
    dsimp only [R]; rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]; norm_num
  have hsub : latticeBall k y R ⊆ Fintype.piFinset box := by
    rw [latticeBall_def]; exact Finset.filter_subset _ _
  have hterm :
      ∀ z ∈ latticeBall k y R,
        (1 : ℝ) ≤ Real.exp (k : ℝ) * ∏ i : Fin k, Real.exp (-lam * ((z i : ℝ) - y i) ^ 2) := by
    intro z hz
    have hball : ∑ i : Fin k, ((z i : ℝ) - y i) ^ 2 ≤ R ^ 2 :=
      (mem_latticeBall_iff (by positivity : 0 ≤ R)).mp hz
    rw [hRsq] at hball
    rw [← Real.exp_sum, ← Real.exp_add]
    refine Real.one_le_exp ?_
    rw [← Finset.mul_sum]
    dsimp only [lam]; linarith
  have hbase : Real.exp 1 * (2 + Real.sqrt (Real.pi / lam)) ≤ 140 := by
    have hexp : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
    have hsqrt_pi : Real.sqrt Real.pi < 1.78 := by
      rw [Real.sqrt_lt' (by norm_num)]; linarith [Real.pi_lt_d2]
    have hsqrt_eq : Real.sqrt (Real.pi / lam) = 26 * Real.sqrt Real.pi := by
      have hdiv : Real.pi / lam = 26 ^ 2 * Real.pi := by dsimp only [lam]; ring
      rw [hdiv, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    rw [hsqrt_eq]
    nlinarith [Real.exp_pos 1, Real.sqrt_nonneg Real.pi]
  have hreal : ((latticeBall k y R).card : ℝ) ≤ (140 : ℝ) ^ k := by
    calc
      ((latticeBall k y R).card : ℝ)
          = ∑ _z ∈ latticeBall k y R, (1 : ℝ) := by simp
      _ ≤ ∑ z ∈ latticeBall k y R,
            Real.exp (k : ℝ) * ∏ i : Fin k, Real.exp (-lam * ((z i : ℝ) - y i) ^ 2) :=
          Finset.sum_le_sum hterm
      _ = Real.exp (k : ℝ) *
            ∑ z ∈ latticeBall k y R, ∏ i : Fin k, Real.exp (-lam * ((z i : ℝ) - y i) ^ 2) := by
          rw [Finset.mul_sum]
      _ ≤ Real.exp (k : ℝ) *
            ∑ z ∈ Fintype.piFinset box, ∏ i : Fin k, Real.exp (-lam * ((z i : ℝ) - y i) ^ 2) := by
          gcongr
      _ = Real.exp (k : ℝ) *
            ∏ i : Fin k, ∑ m ∈ box i, Real.exp (-lam * ((m : ℝ) - y i) ^ 2) := by
          rw [Finset.prod_univ_sum]
      _ ≤ Real.exp (k : ℝ) * ∏ _i : Fin k, (2 + Real.sqrt (Real.pi / lam)) := by
          gcongr with i
          exact sum_exp_neg_mul_sq_le hlam (y i) (box i)
      _ = (Real.exp 1 * (2 + Real.sqrt (Real.pi / lam))) ^ k := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, ← Real.exp_nat_mul,
            mul_one]
      _ ≤ (140 : ℝ) ^ k := pow_le_pow_left₀ (by positivity) hbase k
  exact_mod_cast hreal

/-- Polynomial bound $140^{\mathrm{jlDim}(m)} \le 140^2 (6m)^{120}$ for $m \ge 1$. -/
theorem pow_jlDim_le {m : ℕ} (hm : 1 ≤ m) :
    140 ^ jlDim m ≤ 140 ^ 2 * (6 * m) ^ 120 := by
  have hm_pos : (0 : ℝ) < 6 * (m : ℝ) := by positivity
  have hm_ge6 : (6 : ℝ) ≤ 6 * (m : ℝ) := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hlog_nonneg : 0 ≤ Real.log (6 * (m : ℝ)) := Real.log_nonneg (by linarith)
  have hdim_le : (jlDim m : ℝ) ≤ 24 * Real.log (6 * (m : ℝ)) + 1 := by
    rw [jlDim_def, Nat.cast_max]
    exact max_le (by push_cast; linarith) (Nat.ceil_lt_add_one (by linarith)).le
  have hlog140 : Real.log 140 < 5 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 140)]
    have hexp1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hexp5 : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hexp5]
    have hpow : (2.7 : ℝ) ^ 5 < Real.exp 1 ^ 5 :=
      pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
    norm_num at hpow
    linarith
  have hreal : ((140 : ℝ) ^ jlDim m) ≤ (140 : ℝ) ^ 2 * (6 * (m : ℝ)) ^ 120 := by
    calc
      (140 : ℝ) ^ jlDim m
          = (140 : ℝ) ^ (jlDim m : ℝ) := (Real.rpow_natCast 140 (jlDim m)).symm
      _ ≤ (140 : ℝ) ^ (24 * Real.log (6 * (m : ℝ)) + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 140) hdim_le
      _ = Real.exp (Real.log 140 * (24 * Real.log (6 * (m : ℝ)))) * 140 := by
          rw [Real.rpow_add (by norm_num : (0 : ℝ) < 140), Real.rpow_one,
            Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 140)]
      _ ≤ Real.exp (5 * (24 * Real.log (6 * (m : ℝ)))) * 140 := by gcongr
      _ = Real.exp ((120 : ℕ) * Real.log (6 * (m : ℝ))) * 140 := by
          congr 2; norm_num; ring
      _ = (6 * (m : ℝ)) ^ 120 * 140 := by rw [Real.exp_nat_mul, Real.exp_log hm_pos]
      _ ≤ (140 : ℝ) ^ 2 * (6 * (m : ℝ)) ^ 120 := by
          have hpos : 0 ≤ (6 * (m : ℝ)) ^ 120 := by positivity
          nlinarith
  exact_mod_cast hreal

/-! ### 3. Concrete JL + Lattice-Ball Builder `buildJLANN` -/

private noncomputable def canonicalPointList {d : ℕ} (X : Finset (LpSpace 2 d)) :
    List (LpSpace 2 d) :=
  ((X.image fun x ↦ toLex (WithLp.ofLp x)).sort (· ≤ ·)).map
    fun l ↦ WithLp.toLp (ENNReal.ofReal 2) (ofLex l)

private theorem mem_canonicalPointList_iff {d : ℕ} (X : Finset (LpSpace 2 d)) (x : LpSpace 2 d) :
    x ∈ canonicalPointList X ↔ x ∈ X := by
  dsimp only [canonicalPointList]
  simp only [List.mem_map, Finset.mem_sort, Finset.mem_image]
  constructor
  · rintro ⟨l, ⟨y, hy, rfl⟩, rfl⟩; simpa using hy
  · intro hx; exact ⟨toLex (WithLp.ofLp x), ⟨x, hx, rfl⟩, rfl⟩

private noncomputable def scaledProj {d kMax : ℕ} (k : ℕ) (hk : k ≤ kMax) (r : ℝ)
    (G : Fin kMax → Fin d → ℝ) (x : LpSpace 2 d) : Fin k → ℝ :=
  let G' : Fin k → Fin d → ℝ := truncateRows hk G
  let step : ℝ := r / (20 * Real.sqrt (k : ℝ))
  fun i ↦ ((1 / Real.sqrt (k : ℝ)) * ∑ j : Fin d, G' i j * WithLp.ofLp x j) / step

private noncomputable def jlKeys {d kMax : ℕ} (X : Finset (LpSpace 2 d))
    (hk : jlDim X.card ≤ kMax) (r : ℝ) (G : Fin kMax → Fin d → ℝ) :
    Finset (Lex (Fin (jlDim X.card) → ℤ)) :=
  X.biUnion fun x ↦
    (latticeBall (jlDim X.card) (scaledProj (jlDim X.card) hk r G x)
      (26 * Real.sqrt (jlDim X.card : ℝ))).image toLex

private noncomputable def jlValFn {d kMax : ℕ} (X : Finset (LpSpace 2 d)) (hX : X.Nonempty)
    (hk : jlDim X.card ≤ kMax) (r : ℝ) (G : Fin kMax → Fin d → ℝ)
    (z : Lex (Fin (jlDim X.card) → ℤ)) : Fin d → ℝ :=
  let k : ℕ := jlDim X.card
  match (canonicalPointList X).find? (fun x ↦
    @decide (∑ i : Fin k, ((ofLex z i : ℝ) - scaledProj k hk r G x i) ^ 2 ≤
      (26 * Real.sqrt (k : ℝ)) ^ 2) (Classical.propDecidable _)) with
  | some x => WithLp.ofLp x
  | none => WithLp.ofLp hX.choose

/-- Concrete randomized $(2, r)$-ANN builder on `ConcreteANN.jlGrid` for a nonempty dataset
`X : Finset (LpSpace 2 d)` using the first `jlDim X.card` rows of an ambient `kMax × d` Gaussian
matrix `G`. -/
noncomputable def buildJLANN {d kMax : ℕ} (X : Finset (LpSpace 2 d)) (hX : X.Nonempty)
    (hk : jlDim X.card ≤ kMax) (r : ℝ) (G : Fin kMax → Fin d → ℝ) : ConcreteANN d :=
  let k : ℕ := jlDim X.card
  ConcreteANN.jlGrid k (truncateRows hk G) (r / (20 * Real.sqrt (k : ℝ)))
    (WithLp.ofLp hX.choose) (KeyTree.ofFinset (jlKeys X hk r G) (jlValFn X hX hk r G))

private theorem evalLp_buildJLANN_eq_find {d kMax : ℕ} (X : Finset (LpSpace 2 d))
    (hX : X.Nonempty) (hk : jlDim X.card ≤ kMax) (r : ℝ) (G : Fin kMax → Fin d → ℝ)
    (q : LpSpace 2 d) :
    let k : ℕ := jlDim X.card
    let projX : LpSpace 2 d → Fin k → ℝ := scaledProj k hk r G
    let zQ : Fin k → ℤ := fun i ↦ Int.floor (projX q i)
    (buildJLANN X hX hk r G).evalLp 2 q =
      ((canonicalPointList X).find? (fun x ↦
        @decide (∑ i : Fin k, ((zQ i : ℝ) - projX x i) ^ 2 ≤ (26 * Real.sqrt (k : ℝ)) ^ 2)
          (Classical.propDecidable _))).getD hX.choose := by
  dsimp only [buildJLANN]
  rw [ConcreteANN.evalLp_def, ConcreteANN.eval_jlGrid]
  let k : ℕ := jlDim X.card
  let projX : LpSpace 2 d → Fin k → ℝ := scaledProj k hk r G
  let zQ : Fin k → ℤ := fun i ↦ Int.floor (projX q i)
  let pred : LpSpace 2 d → Bool := fun x ↦
    @decide (∑ i : Fin k, ((zQ i : ℝ) - projX x i) ^ 2 ≤ (26 * Real.sqrt (k : ℝ)) ^ 2)
      (Classical.propDecidable _)
  change WithLp.toLp (ENNReal.ofReal 2)
      (((KeyTree.ofFinset (jlKeys X hk r G) (jlValFn X hX hk r G)).lookup (toLex zQ)).getD
        (WithLp.ofLp hX.choose)) =
    ((canonicalPointList X).find? pred).getD hX.choose
  have hR : (0 : ℝ) ≤ 26 * Real.sqrt (k : ℝ) := by positivity
  by_cases hmem : toLex zQ ∈ jlKeys X hk r G
  · rw [KeyTree.lookup_ofFinset_of_mem (jlValFn X hX hk r G) hmem, Option.getD_some]
    dsimp only [jlValFn, ofLex_toLex]
    change WithLp.toLp (ENNReal.ofReal 2)
      (match (canonicalPointList X).find? pred with
        | some x => WithLp.ofLp x
        | none => WithLp.ofLp hX.choose) = ((canonicalPointList X).find? pred).getD hX.choose
    cases (canonicalPointList X).find? pred <;> rfl
  · rw [KeyTree.lookup_ofFinset_of_not_mem (jlValFn X hX hk r G) hmem, Option.getD_none]
    have hnone : (canonicalPointList X).find? pred = none := by
      rw [List.find?_eq_none]
      intro x hx htrue
      have hxX : x ∈ X := (mem_canonicalPointList_iff X x).mp hx
      have hball : zQ ∈ latticeBall k (projX x) (26 * Real.sqrt (k : ℝ)) :=
        (mem_latticeBall_iff hR).mpr (of_decide_eq_true htrue)
      exact hmem (Finset.mem_biUnion.mpr ⟨x, hxX, Finset.mem_image.mpr ⟨zQ, hball, rfl⟩⟩)
    rw [hnone, Option.getD_none]

private theorem measurableSet_list_find_getD {Ω α : Type*} [MeasurableSpace Ω]
    (l : List α) (P : α → Ω → Prop) (hP : ∀ a ∈ l, MeasurableSet {ω | P a ω}) (d₀ y : α) :
    MeasurableSet
      {ω : Ω | ((l.find? fun a ↦ @decide (P a ω) (Classical.propDecidable _)).getD d₀) = y} := by
  induction l with
  | nil =>
    simp only [List.find?_nil, Option.getD_none]
    exact MeasurableSet.const (d₀ = y)
  | cons a t ih =>
    have hPa : MeasurableSet {ω | P a ω} := hP a (List.mem_cons_self ..)
    have hPt : MeasurableSet
        {ω | ((t.find? fun b ↦ @decide (P b ω) (Classical.propDecidable _)).getD d₀) = y} :=
      ih fun b hb ↦ hP b (List.mem_cons_of_mem _ hb)
    have heq :
        {ω : Ω |
          (((a :: t).find? fun b ↦ @decide (P b ω) (Classical.propDecidable _)).getD d₀) = y} =
          ({ω | P a ω} ∩ {ω | a = y}) ∪
            ({ω | P a ω}ᶜ ∩
              {ω | ((t.find? fun b ↦ @decide (P b ω) (Classical.propDecidable _)).getD d₀) =
                y}) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
        List.find?_cons]
      by_cases h : P a ω <;> simp [h]
    rw [heq]
    exact (hPa.inter (MeasurableSet.const (a = y))).union (hPa.compl.inter hPt)

private theorem measurable_scaledProj {d kMax : ℕ} (k : ℕ) (hk : k ≤ kMax) (r : ℝ)
    (x : LpSpace 2 d) (i : Fin k) :
    Measurable fun G : Fin kMax → Fin d → ℝ ↦ scaledProj k hk r G x i := by
  dsimp only [scaledProj]
  refine (Measurable.const_mul ?_ _).div_const _
  refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
  have hGij : Measurable fun G : Fin kMax → Fin d → ℝ ↦ G (Fin.castLE hk i) j :=
    (measurable_pi_apply j).comp (measurable_pi_apply (Fin.castLE hk i))
  exact hGij.mul_const (WithLp.ofLp x j)

/-! ### 4. Correctness of `buildJLANN` -/

private def toEucl {d : ℕ} (x : LpSpace 2 d) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (WithLp.ofLp x)

private theorem toEucl_sub {d : ℕ} (x y : LpSpace 2 d) :
    toEucl (x - y) = toEucl x - toEucl y := by
  rfl

private theorem norm_toEucl_sq {d : ℕ} (x : LpSpace 2 d) :
    ‖toEucl x‖ ^ 2 = ‖x‖ ^ 2 := by
  have h1 : ‖toEucl x‖ ^ 2 = ∑ i : Fin d, (WithLp.ofLp x i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [toEucl]
  have h2 : ‖x‖ ^ 2 = ∑ i : Fin d, (WithLp.ofLp x i) ^ 2 := by
    have h := lpSpace_norm_rpow (by norm_num : (0 : ℝ) < 2) x
    rw [Real.rpow_two] at h
    rw [h]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.rpow_two, sq_abs]
  rw [h1, h2]

private theorem norm_toEucl {d : ℕ} (x : LpSpace 2 d) :
    ‖toEucl x‖ = ‖x‖ := by
  have hsq := norm_toEucl_sq x
  have h1 : 0 ≤ ‖toEucl x‖ := norm_nonneg _
  have h2 : 0 ≤ ‖x‖ := norm_nonneg _
  nlinarith

private theorem dist_eq_norm_toEucl {d : ℕ} (x y : LpSpace 2 d) :
    dist x y = ‖toEucl (x - y)‖ := by
  rw [norm_toEucl, dist_eq_norm]

private theorem measurable_gaussianProjection_norm_sq {k d : ℕ}
    (v : EuclideanSpace ℝ (Fin d)) :
    Measurable fun G : Fin k → Fin d → ℝ ↦ ‖gaussianProjectionLinearMap G v‖ ^ 2 := by
  have heq :
      (fun G : Fin k → Fin d → ℝ ↦ ‖gaussianProjectionLinearMap G v‖ ^ 2) =
        fun G ↦ (∑ i : Fin k, (∑ j : Fin d, G i j * v j) ^ 2) / (k : ℝ) := by
    ext G
    exact norm_sq_gaussianProjectionLinearMap G v
  rw [heq]
  refine (Finset.measurable_sum Finset.univ fun i _ ↦ ?_).div_const _
  refine (Finset.measurable_sum Finset.univ fun j _ ↦ ?_).pow_const 2
  have hGij : Measurable fun G : Fin k → Fin d → ℝ ↦ G i j :=
    (measurable_pi_apply j).comp (measurable_pi_apply i)
  exact hGij.mul_const (v j)

/-- The concrete JL + lattice-ball builder `buildJLANN` is a measurable randomized $(2, r)$-ANN
data structure for $\ell_2^d$ with success probability at least $2/3$. -/
theorem isMeasurableRandomizedANN_buildJLANN {d kMax : ℕ} (_hd : 1 ≤ d)
    (X : Finset (LpSpace 2 d)) (hX : X.Nonempty) (hk : jlDim X.card ≤ kMax)
    {r : ℝ} (hr : 0 < r) :
    IsMeasurableRandomizedANN (jlGaussianMatrixMeasure kMax d) X 2 r
      (buildJLANN X hX hk r) := by
  rw [isMeasurableRandomizedANN_iff, isMeasurableRandomizedANNWithProb_iff]
  let k : ℕ := jlDim X.card
  have hk_pos : 1 ≤ k := jlDim_pos X.card
  have hk_real_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrtk_pos : (0 : ℝ) < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_real_pos
  let step : ℝ := r / (20 * Real.sqrt (k : ℝ))
  have hstep_pos : 0 < step := by positivity
  refine ⟨by norm_num, hr, ?_, ?_, ?_⟩
  · intro G q
    rw [evalLp_buildJLANN_eq_find]
    cases hfind :
        (canonicalPointList X).find? (fun x ↦
          @decide (∑ i : Fin k,
            ((Int.floor (scaledProj k hk r G q i) : ℝ) - scaledProj k hk r G x i) ^ 2 ≤
              (26 * Real.sqrt (k : ℝ)) ^ 2) (Classical.propDecidable _)) with
    | none => exact hX.choose_spec
    | some x => exact (mem_canonicalPointList_iff X x).mp (List.mem_of_find?_eq_some hfind)
  · intro q y
    have hset :
        {G : Fin kMax → Fin d → ℝ | (buildJLANN X hX hk r G).evalLp 2 q = y} =
          {G : Fin kMax → Fin d → ℝ |
            (((canonicalPointList X).find? fun x ↦
              @decide (∑ i : Fin k,
                ((Int.floor (scaledProj k hk r G q i) : ℝ) - scaledProj k hk r G x i) ^ 2 ≤
                  (26 * Real.sqrt (k : ℝ)) ^ 2) (Classical.propDecidable _)).getD
              hX.choose) = y} := by
      ext G
      simp only [Set.mem_ofPred_eq, evalLp_buildJLANN_eq_find, k]
    rw [hset]
    refine measurableSet_list_find_getD (canonicalPointList X) _ (fun x _ ↦ ?_) hX.choose y
    have hmeas :
        Measurable fun G : Fin kMax → Fin d → ℝ ↦
          ∑ i : Fin k,
            ((Int.floor (scaledProj k hk r G q i) : ℝ) - scaledProj k hk r G x i) ^ 2 := by
      refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
      have hfloor :
          Measurable fun G : Fin kMax → Fin d → ℝ ↦ (Int.floor (scaledProj k hk r G q i) : ℝ) :=
        measurable_from_top.comp (Int.measurable_floor.comp (measurable_scaledProj k hk r q i))
      exact (hfloor.sub (measurable_scaledProj k hk r x i)).pow_const 2
    exact measurableSet_le hmeas measurable_const
  · intro q hq
    rw [hasNearNeighborIn_iff] at hq
    obtain ⟨xStar, hxStar_mem, hxStar_dist⟩ := hq
    let μ := jlGaussianMatrixMeasure kMax d
    let μk := jlGaussianMatrixMeasure k d
    let badX : LpSpace 2 d → Set (Fin k → Fin d → ℝ) := fun x ↦
      {G' | ‖gaussianProjectionLinearMap G' (toEucl (x - q))‖ ^ 2 <
          (1 - (1 / 2 : ℝ)) * ‖toEucl (x - q)‖ ^ 2 ∨
        (1 + (1 / 2 : ℝ)) * ‖toEucl (x - q)‖ ^ 2 <
          ‖gaussianProjectionLinearMap G' (toEucl (x - q))‖ ^ 2}
    have hbadX_meas : ∀ x : LpSpace 2 d, MeasurableSet (badX x) := fun x ↦ by
      have hm := measurable_gaussianProjection_norm_sq (k := k) (toEucl (x - q))
      exact (measurableSet_lt hm measurable_const).union (measurableSet_lt measurable_const hm)
    let BadJL : Set (Fin kMax → Fin d → ℝ) := ⋃ x ∈ X, truncateRows hk ⁻¹' badX x
    have hBadJL_meas : MeasurableSet BadJL :=
      Finset.measurableSet_biUnion X fun x _ ↦ (hbadX_meas x).preimage (measurable_truncateRows hk)
    have hmp := measurePreserving_truncateRows (d := d) hk
    have hper_x : ∀ x ∈ X, μ.real (truncateRows hk ⁻¹' badX x) ≤ 1 / (3 * (X.card : ℝ)) := by
      intro x _
      have hpre_eq : μ.real (truncateRows hk ⁻¹' badX x) = μk.real (badX x) := by
        rw [Measure.real_def, Measure.real_def,
          hmp.measure_preimage (hbadX_meas x).nullMeasurableSet]
      rw [hpre_eq]
      have hjl :=
        measureReal_norm_sq_gaussianProjectionLinearMap_two_sided_le (n := d) hk_pos
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) (toEucl (x - q))
      have hk_log : 24 * Real.log (6 * (X.card : ℝ)) ≤ (k : ℝ) := jlDim_ge_log hX.card_pos
      have h6card_pos : (0 : ℝ) < 6 * (X.card : ℝ) := by positivity
      calc
        μk.real (badX x)
            ≤ 2 * Real.exp (-(k : ℝ) * ((1 / 2 : ℝ) ^ 2 / 2 - (1 / 2 : ℝ) ^ 3 / 3) / 2) := hjl
        _ = 2 * Real.exp (-(k : ℝ) / 24) := by congr 2; ring
        _ ≤ 2 * Real.exp (-Real.log (6 * (X.card : ℝ))) := by gcongr; linarith
        _ = 2 * (6 * (X.card : ℝ))⁻¹ := by rw [Real.exp_neg, Real.exp_log h6card_pos]
        _ = 1 / (3 * (X.card : ℝ)) := by field_simp; ring
    have hBadJL_le : μ.real BadJL ≤ 1 / 3 := by
      have hcard_ne : (X.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hX.card_pos.ne'
      calc
        μ.real BadJL
            ≤ ∑ x ∈ X, μ.real (truncateRows hk ⁻¹' badX x) := measureReal_biUnion_finset_le _ _
        _ ≤ ∑ _x ∈ X, (1 / (3 * (X.card : ℝ))) := Finset.sum_le_sum hper_x
        _ = (X.card : ℝ) * (1 / (3 * (X.card : ℝ))) := by simp
        _ = 1 / 3 := by field_simp
    have hGood_ge : 2 / 3 ≤ μ.real BadJLᶜ := by
      have hcompl := probReal_compl_eq_one_sub (μ := μ) hBadJL_meas
      linarith
    refine hGood_ge.trans (measureReal_mono ?_)
    intro G hG
    have hGood :
        ∀ x ∈ X,
          (1 / 2 : ℝ) * ‖toEucl (x - q)‖ ^ 2 ≤
            ‖gaussianProjectionLinearMap (truncateRows hk G) (toEucl (x - q))‖ ^ 2 ∧
          ‖gaussianProjectionLinearMap (truncateRows hk G) (toEucl (x - q))‖ ^ 2 ≤
            (3 / 2 : ℝ) * ‖toEucl (x - q)‖ ^ 2 := by
      intro x hx
      have hnot : G ∉ truncateRows hk ⁻¹' badX x := fun hmem ↦ hG (Set.mem_biUnion hx hmem)
      have h1 :
          ¬ (‖gaussianProjectionLinearMap (truncateRows hk G) (toEucl (x - q))‖ ^ 2 <
            (1 - (1 / 2 : ℝ)) * ‖toEucl (x - q)‖ ^ 2) := fun h ↦ hnot (Or.inl h)
      have h2 :
          ¬ ((1 + (1 / 2 : ℝ)) * ‖toEucl (x - q)‖ ^ 2 <
            ‖gaussianProjectionLinearMap (truncateRows hk G) (toEucl (x - q))‖ ^ 2) :=
        fun h ↦ hnot (Or.inr h)
      constructor <;> linarith
    let P := gaussianProjectionLinearMap (truncateRows hk G)
    let zQ : Fin k → ℤ := fun i ↦ Int.floor (scaledProj k hk r G q i)
    let zVec : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 fun i ↦ step * (zQ i : ℝ)
    have hproj_eq : ∀ (x : LpSpace 2 d) (i : Fin k),
        step * scaledProj k hk r G x i = P (toEucl x) i := by
      intro x i
      dsimp only [scaledProj, P]
      rw [mul_div_cancel₀ _ hstep_pos.ne', gaussianProjectionLinearMap_apply]
      rfl
    have hdist_zVec : ∀ x : LpSpace 2 d,
        ‖zVec - P (toEucl x)‖ ^ 2 =
          step ^ 2 * ∑ i : Fin k, ((zQ i : ℝ) - scaledProj k hk r G x i) ^ 2 := by
      intro x
      rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcoord : (zVec - P (toEucl x)) i = step * ((zQ i : ℝ) - scaledProj k hk r G x i) := by
        change step * (zQ i : ℝ) - P (toEucl x) i = _
        rw [← hproj_eq x i]; ring
      rw [hcoord, Real.norm_eq_abs, sq_abs, mul_pow]
    have hzQ_q : ‖zVec - P (toEucl q)‖ ≤ (1 / 20 : ℝ) * r := by
      have hsq : ‖zVec - P (toEucl q)‖ ^ 2 ≤ ((1 / 20 : ℝ) * r) ^ 2 := by
        rw [hdist_zVec q]
        have hsum_le :
            ∑ i : Fin k, ((zQ i : ℝ) - scaledProj k hk r G q i) ^ 2 ≤ (k : ℝ) := by
          calc
            ∑ i : Fin k, ((zQ i : ℝ) - scaledProj k hk r G q i) ^ 2
                ≤ ∑ _i : Fin k, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
                  have h1 : (zQ i : ℝ) ≤ scaledProj k hk r G q i := Int.floor_le _
                  have h2 : scaledProj k hk r G q i < (zQ i : ℝ) + 1 := Int.lt_floor_add_one _
                  nlinarith
            _ = (k : ℝ) := by simp
        have hstep_sq : step ^ 2 * (k : ℝ) = ((1 / 20 : ℝ) * r) ^ 2 := by
          dsimp only [step]
          rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
          have hk_ne : (k : ℝ) ≠ 0 := hk_real_pos.ne'
          field_simp
        calc
          step ^ 2 * ∑ i : Fin k, ((zQ i : ℝ) - scaledProj k hk r G q i) ^ 2
              ≤ step ^ 2 * (k : ℝ) := mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
          _ = ((1 / 20 : ℝ) * r) ^ 2 := hstep_sq
      nlinarith [norm_nonneg (zVec - P (toEucl q))]
    have hP_xStar : ‖P (toEucl xStar) - P (toEucl q)‖ ≤ (123 / 100 : ℝ) * r := by
      rw [← map_sub, ← toEucl_sub]
      have hgood_star := (hGood xStar hxStar_mem).2
      have hnorm_star : ‖toEucl (xStar - q)‖ ≤ r := by rwa [← dist_eq_norm_toEucl]
      have hsq_star : ‖toEucl (xStar - q)‖ ^ 2 ≤ r ^ 2 := by
        nlinarith [norm_nonneg (toEucl (xStar - q))]
      have hsq : ‖P (toEucl (xStar - q))‖ ^ 2 ≤ ((123 / 100 : ℝ) * r) ^ 2 := by
        nlinarith [sq_nonneg r]
      nlinarith [norm_nonneg (P (toEucl (xStar - q)))]
    have hrad_eq : (26 * Real.sqrt (k : ℝ)) * step = (13 / 10 : ℝ) * r := by
      dsimp only [step]
      have hne : Real.sqrt (k : ℝ) ≠ 0 := hsqrtk_pos.ne'
      field_simp; ring
    have hz_xStar :
        ∑ i : Fin k, ((zQ i : ℝ) - scaledProj k hk r G xStar i) ^ 2 ≤
          (26 * Real.sqrt (k : ℝ)) ^ 2 := by
      have htri : ‖zVec - P (toEucl xStar)‖ ≤ (13 / 10 : ℝ) * r := by
        calc
          ‖zVec - P (toEucl xStar)‖
              = ‖(zVec - P (toEucl q)) - (P (toEucl xStar) - P (toEucl q))‖ := by
                congr 1; abel
          _ ≤ ‖zVec - P (toEucl q)‖ + ‖P (toEucl xStar) - P (toEucl q)‖ := norm_sub_le _ _
          _ ≤ (1 / 20 : ℝ) * r + (123 / 100 : ℝ) * r := add_le_add hzQ_q hP_xStar
          _ ≤ (13 / 10 : ℝ) * r := by linarith
      have hsq : ‖zVec - P (toEucl xStar)‖ ^ 2 ≤ ((26 * Real.sqrt (k : ℝ)) * step) ^ 2 := by
        rw [hrad_eq]; nlinarith [norm_nonneg (zVec - P (toEucl xStar))]
      rw [hdist_zVec xStar, mul_pow] at hsq
      have hstep_sq_pos : 0 < step ^ 2 := sq_pos_of_pos hstep_pos
      nlinarith
    change (buildJLANN X hX hk r G).evalLp 2 q ∈ X ∧
      dist q ((buildJLANN X hX hk r G).evalLp 2 q) ≤ 2 * r
    rw [evalLp_buildJLANN_eq_find]
    cases hfind :
        (canonicalPointList X).find? (fun x ↦
          @decide (∑ i : Fin k, ((zQ i : ℝ) - scaledProj k hk r G x i) ^ 2 ≤
            (26 * Real.sqrt (k : ℝ)) ^ 2) (Classical.propDecidable _)) with
    | none =>
      exfalso
      have hfalse := List.find?_eq_none.mp hfind xStar
        ((mem_canonicalPointList_iff X xStar).mpr hxStar_mem)
      exact hfalse (decide_eq_true hz_xStar)
    | some x =>
      simp only [Option.getD_some]
      have hx_mem : x ∈ X := (mem_canonicalPointList_iff X x).mp (List.mem_of_find?_eq_some hfind)
      have hpred := List.find?_some hfind
      have hx_ball :
          ∑ i : Fin k, ((zQ i : ℝ) - scaledProj k hk r G x i) ^ 2 ≤
            (26 * Real.sqrt (k : ℝ)) ^ 2 :=
        of_decide_eq_true hpred
      have hz_x : ‖zVec - P (toEucl x)‖ ≤ (13 / 10 : ℝ) * r := by
        have hsq : ‖zVec - P (toEucl x)‖ ^ 2 ≤ ((13 / 10 : ℝ) * r) ^ 2 := by
          rw [← hrad_eq, mul_pow, hdist_zVec x]; nlinarith [sq_nonneg step]
        nlinarith [norm_nonneg (zVec - P (toEucl x))]
      have hPx_q : ‖P (toEucl (x - q))‖ ≤ (27 / 20 : ℝ) * r := by
        calc
          ‖P (toEucl (x - q))‖
              = ‖(zVec - P (toEucl q)) - (zVec - P (toEucl x))‖ := by
                rw [toEucl_sub, map_sub]; congr 1; abel
          _ ≤ ‖zVec - P (toEucl q)‖ + ‖zVec - P (toEucl x)‖ := norm_sub_le _ _
          _ ≤ (1 / 20 : ℝ) * r + (13 / 10 : ℝ) * r := add_le_add hzQ_q hz_x
          _ = (27 / 20 : ℝ) * r := by ring
      have hgood_x := (hGood x hx_mem).1
      have hnorm_sq : ‖toEucl (x - q)‖ ^ 2 ≤ (2 * r) ^ 2 := by
        have hP_sq : ‖P (toEucl (x - q))‖ ^ 2 ≤ ((27 / 20 : ℝ) * r) ^ 2 := by
          nlinarith [norm_nonneg (P (toEucl (x - q)))]
        nlinarith [sq_nonneg r]
      have hdist_qx : dist q x ≤ 2 * r := by
        rw [dist_comm, dist_eq_norm_toEucl]
        nlinarith [norm_nonneg (toEucl (x - q))]
      exact ⟨hx_mem, hdist_qx⟩

/-! ### 5. Worst-Case Deterministic Complexity Bounds -/

/-- Absolute exponent $D_0 = 123 > 2$ in the polynomial space and preprocessing-time bounds of
`buildJLANN`. -/
def jlSpaceExp : ℕ := 123

theorem jlSpaceExp_def : jlSpaceExp = 123 := by rfl

/-- Absolute multiplicative constant $C_0$ in the space and preprocessing-time bounds of
`buildJLANN`. -/
def jlSpaceConst : ℕ := 44031 * 140 ^ 2 * 6 ^ 120

theorem jlSpaceConst_def : jlSpaceConst = 44031 * 140 ^ 2 * 6 ^ 120 := by rfl

/-- Absolute multiplicative constant in the query-time bound of `buildJLANN`. -/
def jlQueryConst : ℕ := 44000

theorem jlQueryConst_def : jlQueryConst = 44000 := by rfl

private theorem nat_log_succ_le_self {m : ℕ} (hm : 1 ≤ m) : Nat.log 2 m + 1 ≤ m := by
  have h1 : Nat.log 2 m < 2 ^ Nat.log 2 m := Nat.lt_two_pow_self
  have h2 : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 (by omega)
  omega

private theorem jlKeys_card_le {d kMax : ℕ} (X : Finset (LpSpace 2 d))
    (hk : jlDim X.card ≤ kMax) (r : ℝ) (G : Fin kMax → Fin d → ℝ) :
    (jlKeys X hk r G).card ≤ X.card * 140 ^ jlDim X.card := by
  dsimp only [jlKeys]
  calc
    (X.biUnion fun x ↦
      (latticeBall (jlDim X.card) (scaledProj (jlDim X.card) hk r G x)
        (26 * Real.sqrt (jlDim X.card : ℝ))).image toLex).card
        ≤ ∑ x ∈ X,
            ((latticeBall (jlDim X.card) (scaledProj (jlDim X.card) hk r G x)
              (26 * Real.sqrt (jlDim X.card : ℝ))).image toLex).card :=
          Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ X, 140 ^ jlDim X.card :=
          Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le.trans (card_latticeBall_le _ _)
    _ = X.card * 140 ^ jlDim X.card := by simp

private theorem jlKeys_card_poly_le {d kMax : ℕ} (X : Finset (LpSpace 2 d)) (hX : X.Nonempty)
    (hk : jlDim X.card ≤ kMax) (r : ℝ) (G : Fin kMax → Fin d → ℝ) :
    (jlKeys X hk r G).card ≤ (140 ^ 2 * 6 ^ 120) * X.card ^ 121 := by
  calc
    (jlKeys X hk r G).card ≤ X.card * 140 ^ jlDim X.card := jlKeys_card_le X hk r G
    _ ≤ X.card * (140 ^ 2 * (6 * X.card) ^ 120) :=
        Nat.mul_le_mul_left X.card (pow_jlDim_le hX.card_pos)
    _ = (140 ^ 2 * 6 ^ 120) * X.card ^ 121 := by rw [mul_pow]; ring

private theorem nat_log_keys_card_le {m k s : ℕ} (hs : s ≤ m * 140 ^ k) :
    Nat.log 2 s ≤ Nat.log 2 m + 8 * k := by
  by_cases hs0 : s = 0
  · simp [hs0]
  · have hpow : 140 ^ k ≤ 2 ^ (8 * k) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (by norm_num : 140 ≤ 2 ^ 8) k
    have hm_lt : m < 2 ^ (Nat.log 2 m + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) m
    have hs_lt : s < 2 ^ (Nat.log 2 m + 1 + 8 * k) := by
      calc
        s ≤ m * 140 ^ k := hs
        _ ≤ m * 2 ^ (8 * k) := Nat.mul_le_mul_left m hpow
        _ < 2 ^ (Nat.log 2 m + 1) * 2 ^ (8 * k) :=
            Nat.mul_lt_mul_of_pos_right hm_lt (by positivity)
        _ = 2 ^ (Nat.log 2 m + 1 + 8 * k) := (pow_add 2 _ _).symm
    have hlt := Nat.log_lt_of_lt_pow hs0 hs_lt
    omega

private theorem jlTree_height_le {d kMax : ℕ} (X : Finset (LpSpace 2 d)) (hX : X.Nonempty)
    (hk : jlDim X.card ≤ kMax) (r : ℝ) (G : Fin kMax → Fin d → ℝ) :
    (KeyTree.ofFinset (jlKeys X hk r G) (jlValFn X hX hk r G)).height + 1 ≤
      594 * (Nat.log 2 X.card + 1) := by
  have h1 := KeyTree.height_ofFinset_le (jlKeys X hk r G) (jlValFn X hX hk r G)
  have h2 := nat_log_keys_card_le (jlKeys_card_le X hk r G)
  have h3 := jlDim_le hX.card_pos
  omega

/-- Worst-case deterministic space bound for `buildJLANN`, independent of `kMax`, `r`, and `G`. -/
theorem space_buildJLANN_le {d kMax : ℕ} (hd : 1 ≤ d) (X : Finset (LpSpace 2 d))
    (hX : X.Nonempty) (hk : jlDim X.card ≤ kMax) (r : ℝ) (G : Fin kMax → Fin d → ℝ) :
    (buildJLANN X hX hk r G).space ≤ jlSpaceConst * d * X.card ^ jlSpaceExp := by
  dsimp only [buildJLANN]
  rw [ConcreteANN.space_jlGrid, KeyTree.size_ofFinset, jlSpaceConst_def, jlSpaceExp_def]
  set m := X.card
  set k := jlDim m
  set B := 140 ^ 2 * 6 ^ 120
  have hm : 1 ≤ m := hX.card_pos
  have hk_le_L : k ≤ 74 * (Nat.log 2 m + 1) := by have := jlDim_le hm; omega
  have hk_le_m : k ≤ 74 * m :=
    hk_le_L.trans (Nat.mul_le_mul_left 74 (nat_log_succ_le_self hm))
  have hkeys_le : (jlKeys X hk r G).card ≤ B * m ^ 121 := jlKeys_card_poly_le X hX hk r G
  have hm1_le : m ≤ m ^ 123 := Nat.le_self_pow (by norm_num) m
  have hm122_le : m ^ 122 ≤ m ^ 123 := Nat.pow_le_pow_right hm (by norm_num)
  have hm123_pos : 1 ≤ m ^ 123 := Nat.one_le_pow _ _ hm
  have hB_pos : 1 ≤ B := Nat.mul_pos (by norm_num) (Nat.one_le_pow _ _ (by norm_num))
  have hkd : k * d ≤ 74 * d * m ^ 123 := by
    calc
      k * d ≤ (74 * m) * d := Nat.mul_le_mul_right d hk_le_m
      _ = 74 * d * m := by ring
      _ ≤ 74 * d * m ^ 123 := Nat.mul_le_mul_left (74 * d) hm1_le
  have hk_plus_d : k + d ≤ 75 * d * m := by
    have h1 : k ≤ 74 * d * m := hk_le_m.trans (by nlinarith)
    have h2 : d ≤ d * m := Nat.le_mul_of_pos_right d hm
    calc
      k + d ≤ 74 * d * m + d * m := Nat.add_le_add h1 h2
      _ = 75 * d * m := by ring
  have htab : (jlKeys X hk r G).card * (k + d) ≤ 75 * B * d * m ^ 123 := by
    calc
      (jlKeys X hk r G).card * (k + d)
          ≤ (B * m ^ 121) * (75 * d * m) := Nat.mul_le_mul hkeys_le hk_plus_d
      _ = 75 * B * d * m ^ 122 := by ring
      _ ≤ 75 * B * d * m ^ 123 := Nat.mul_le_mul_left (75 * B * d) hm122_le
  have hd_le : d ≤ d * m ^ 123 := Nat.le_mul_of_pos_right d hm123_pos
  have hcoeff : 75 * B + 75 ≤ 44031 * B := by omega
  calc
    k * d + (jlKeys X hk r G).card * (k + d) + d
        ≤ 74 * d * m ^ 123 + 75 * B * d * m ^ 123 + d * m ^ 123 := by omega
    _ = (75 * B + 75) * d * m ^ 123 := by ring
    _ ≤ (44031 * B) * d * m ^ 123 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcoeff)
    _ = 44031 * 140 ^ 2 * 6 ^ 120 * d * m ^ 123 := by dsimp only [B]; ring

/-- Worst-case deterministic preprocessing-time bound for `buildJLANN`, independent of `kMax`,
`r`, and `G`. -/
theorem preprocTime_buildJLANN_le {d kMax : ℕ} (hd : 1 ≤ d) (X : Finset (LpSpace 2 d))
    (hX : X.Nonempty) (hk : jlDim X.card ≤ kMax) (r : ℝ) (G : Fin kMax → Fin d → ℝ) :
    (buildJLANN X hX hk r G).preprocTime ≤ jlSpaceConst * d * X.card ^ jlSpaceExp := by
  dsimp only [buildJLANN]
  rw [ConcreteANN.preprocTime_jlGrid, KeyTree.size_ofFinset, jlSpaceConst_def, jlSpaceExp_def]
  set m := X.card
  set k := jlDim m
  set B := 140 ^ 2 * 6 ^ 120
  have hm : 1 ≤ m := hX.card_pos
  have hk_le_L : k ≤ 74 * (Nat.log 2 m + 1) := by have := jlDim_le hm; omega
  have hk_le_m : k ≤ 74 * m :=
    hk_le_L.trans (Nat.mul_le_mul_left 74 (nat_log_succ_le_self hm))
  have hkeys_le : (jlKeys X hk r G).card ≤ B * m ^ 121 := jlKeys_card_poly_le X hX hk r G
  have hheight :
      (KeyTree.ofFinset (jlKeys X hk r G) (jlValFn X hX hk r G)).height + 1 ≤ 594 * m :=
    (jlTree_height_le X hX hk r G).trans (Nat.mul_le_mul_left 594 (nat_log_succ_le_self hm))
  have hm1_le : m ≤ m ^ 123 := Nat.le_self_pow (by norm_num) m
  have hm1_sq : m ≤ m ^ 2 := Nat.le_self_pow (by norm_num) m
  have hkd : k * d ≤ 74 * d * m ^ 123 := by
    calc
      k * d ≤ (74 * m) * d := Nat.mul_le_mul_right d hk_le_m
      _ = 74 * d * m := by ring
      _ ≤ 74 * d * m ^ 123 := Nat.mul_le_mul_left (74 * d) hm1_le
  have hkd_sq : k * d ≤ 74 * d * m ^ 2 := by
    calc
      k * d ≤ (74 * m) * d := Nat.mul_le_mul_right d hk_le_m
      _ = 74 * d * m := by ring
      _ ≤ 74 * d * m ^ 2 := Nat.mul_le_mul_left (74 * d) hm1_sq
  have hkh :
      k * ((KeyTree.ofFinset (jlKeys X hk r G) (jlValFn X hX hk r G)).height + 1) ≤
        43956 * d * m ^ 2 := by
    calc
      k * ((KeyTree.ofFinset (jlKeys X hk r G) (jlValFn X hX hk r G)).height + 1)
          ≤ (74 * m) * (594 * m) := Nat.mul_le_mul hk_le_m hheight
      _ = 43956 * m ^ 2 := by ring
      _ ≤ 43956 * d * m ^ 2 := by
          have : 1 * (43956 * m ^ 2) ≤ d * (43956 * m ^ 2) := Nat.mul_le_mul_right _ hd
          linarith
  have hinner :
      k * d + k * ((KeyTree.ofFinset (jlKeys X hk r G) (jlValFn X hX hk r G)).height + 1) ≤
        44030 * d * m ^ 2 := by
    calc
      _ ≤ 74 * d * m ^ 2 + 43956 * d * m ^ 2 := Nat.add_le_add hkd_sq hkh
      _ = 44030 * d * m ^ 2 := by ring
  have hprod :
      (jlKeys X hk r G).card *
          (k * d + k * ((KeyTree.ofFinset (jlKeys X hk r G) (jlValFn X hX hk r G)).height + 1)) ≤
        44030 * B * d * m ^ 123 := by
    calc
      _ ≤ (B * m ^ 121) * (44030 * d * m ^ 2) := Nat.mul_le_mul hkeys_le hinner
      _ = 44030 * B * d * m ^ 123 := by ring
  have hB_ge : 74 ≤ B := by
    have h6 : 1 ≤ 6 ^ 120 := Nat.one_le_pow _ _ (by norm_num)
    have h140 : 74 ≤ 140 ^ 2 := by norm_num
    dsimp only [B]; nlinarith
  have hcoeff : 44030 * B + 74 ≤ 44031 * B := by omega
  calc
    (jlKeys X hk r G).card *
        (k * d + k * ((KeyTree.ofFinset (jlKeys X hk r G) (jlValFn X hX hk r G)).height + 1)) +
        k * d
        ≤ 44030 * B * d * m ^ 123 + 74 * d * m ^ 123 := Nat.add_le_add hprod hkd
    _ = (44030 * B + 74) * d * m ^ 123 := by ring
    _ ≤ (44031 * B) * d * m ^ 123 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcoeff)
    _ = 44031 * 140 ^ 2 * 6 ^ 120 * d * m ^ 123 := by dsimp only [B]; ring

/-- Worst-case deterministic query-time bound for `buildJLANN`, independent of `kMax`, `r`, and
`G`. -/
theorem queryTime_buildJLANN_le {d kMax : ℕ} (hd : 1 ≤ d) (X : Finset (LpSpace 2 d))
    (hX : X.Nonempty) (hk : jlDim X.card ≤ kMax) (r : ℝ) (G : Fin kMax → Fin d → ℝ) :
    (buildJLANN X hX hk r G).queryTime ≤
      jlQueryConst * (d * (Nat.log 2 X.card + 1) + (Nat.log 2 X.card + 1) ^ 2) := by
  dsimp only [buildJLANN]
  rw [ConcreteANN.queryTime_jlGrid, jlQueryConst_def]
  set m := X.card
  set k := jlDim m
  set L := Nat.log 2 m + 1
  have hm : 1 ≤ m := hX.card_pos
  have hk_le_L : k ≤ 74 * L := by have := jlDim_le hm; omega
  have hheight := jlTree_height_le X hX hk r G
  have hkd : k * d ≤ 74 * (d * L) := by
    calc
      k * d ≤ (74 * L) * d := Nat.mul_le_mul_right d hk_le_L
      _ = 74 * (d * L) := by ring
  have hk_le_dL : k ≤ 74 * (d * L) := by
    have : 74 * L ≤ 74 * L * d := Nat.le_mul_of_pos_right _ hd
    have heq : 74 * L * d = 74 * (d * L) := by ring
    omega
  have hkh :
      k * ((KeyTree.ofFinset (jlKeys X hk r G) (jlValFn X hX hk r G)).height + 1) ≤
        43956 * L ^ 2 := by
    calc
      _ ≤ (74 * L) * (594 * L) := Nat.mul_le_mul hk_le_L hheight
      _ = 43956 * L ^ 2 := by ring
  calc
    k * d + k + k * ((KeyTree.ofFinset (jlKeys X hk r G) (jlValFn X hX hk r G)).height + 1)
        ≤ 74 * (d * L) + 74 * (d * L) + 43956 * L ^ 2 := by omega
    _ ≤ 44000 * (d * L + L ^ 2) := by
          have : 44000 * (d * L + L ^ 2) = 44000 * (d * L) + 44000 * L ^ 2 := by ring
          omega

end Papers.arxiv_2603_21148
