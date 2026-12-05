module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingying Cai, Cole Jeznach, Xavier Tolsa,
   "Failure of dimension drop for harmonic measure on Ahlfors regular flat boundaries",
   arXiv:2610.15805, https://arxiv.org/abs/2610.15805. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.HarmonicMeasure.Basic
public import PaperLib.MeasureTheory.Geometric.AhlforsRegular
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2610_15805.ChebyshevNodes

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Inductive $N$-adic Tree Construction, Ahlfors Regularity, and Discrete Potential Limits

Formalization of the inductive $N$-adic tree construction on $\mathbb{R} \subset \mathbb{C}$ from
Cai--Jeznach--Tolsa (arXiv:2610.15805): nearest-common-ancestor shell decomposition and
separation, Hausdorff convergence $K_n \to K$, weak convergence $\mu_n \rightharpoonup \mu$ to a
compact $s$-Ahlfors regular probability measure supported on $K$, and the discrete-to-continuous
logarithmic potential limit theorem. All results use standard Lean axioms.

## Main declarations (`namespace Papers.«arxiv-2610.15805»`)

* Shells & separation: `ncaShell`, `card_ncaShell`, `card_image_ncaShell`,
  `abs_treePt_sub_prefix_le_mul_sin`, `treePt_sep_sharp`, `treePt_sep_nca`.
* Convergence & Ahlfors regularity: `tendsto_hausdorffDist_treeLevelSetℂ`,
  `tendsto_treeLevelProbMeasure`, `isAhlforsRegularUpTo_treeLimitMeasure`,
  `isAhlforsDavidRegularSet_treeLimitSetℂ`, `lemma_ahlfors_regular`.
* Potential limits: `planarLogPotential_treeLimitMapℂ_eq_of_tendsto`,
  `planarLogPotential_eqOn_const_of_discrete_approx`,
  `planarLogPotential_eqOn_const_of_chebProfile_approx`.
-/

public section

namespace Papers.arxiv_2610_15805

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

/-! ### Section 1: Definitions, Word Prefixes, and NCA Shells -/

section Definitions

/-- Truncate a length-`n` word `w : Fin n → Fin N` to its length-`m` prefix (`m ≤ n`). -/
def wordPrefix {N m n : ℕ} (h : m ≤ n) (w : Fin n → Fin N) : Fin m → Fin N :=
  fun i ↦ w (Fin.castLE h i)
/-- Definitional formula for `wordPrefix`. -/
theorem wordPrefix_def {N m n : ℕ} (h : m ≤ n) (w : Fin n → Fin N) :
    wordPrefix h w = fun i ↦ w (Fin.castLE h i) := by rfl
/-- Evaluation of `wordPrefix` at `i : Fin m`. -/
@[simp] theorem wordPrefix_apply {N m n : ℕ} (h : m ≤ n) (w : Fin n → Fin N) (i : Fin m) :
    wordPrefix h w i = w (Fin.castLE h i) := by rfl

/-- Length-`n` prefix of an infinite word `ω : ℕ → Fin N`. -/
def seqPrefix {N : ℕ} (n : ℕ) (ω : ℕ → Fin N) : Fin n → Fin N := fun i ↦ ω i.1
/-- Definitional formula for `seqPrefix`. -/
theorem seqPrefix_def {N : ℕ} (n : ℕ) (ω : ℕ → Fin N) : seqPrefix n ω = fun i ↦ ω i.1 := by rfl
/-- Evaluation of `seqPrefix` at `i : Fin n`. -/
@[simp] theorem seqPrefix_apply {N : ℕ} (n : ℕ) (ω : ℕ → Fin N) (i : Fin n) :
    seqPrefix n ω i = ω i.1 := by rfl
/-- `wordPrefix` of `seqPrefix` truncates to the shorter prefix. -/
@[simp] theorem wordPrefix_seqPrefix {N m n : ℕ} (h : m ≤ n) (ω : ℕ → Fin N) :
    wordPrefix h (seqPrefix n ω) = seqPrefix m ω := by rfl
/-- `wordPrefix` at full length is the identity. -/
@[simp] theorem wordPrefix_refl {N n : ℕ} (w : Fin n → Fin N) :
    wordPrefix (le_refl n) w = w := by rfl

section TreeObjects
variable {N : ℕ} (r : ℝ) (a : ∀ n, (Fin n → Fin N) → ℝ) (Q : ∀ n, (Fin n → Fin N) → ℝ → ℝ)

/-- Inductive real coordinate of node `w : Fin n → Fin N` in the $N$-adic tree. -/
noncomputable def treePt : ∀ n, (Fin n → Fin N) → ℝ
  | 0, _ => 0
  | n + 1, w => treePt n (Fin.init w) +
      a n (Fin.init w) * r ^ n * Q n (Fin.init w) (chebNode N (w (Fin.last n)))
/-- At generation `0`, `treePt` is `0`. -/
@[simp] theorem treePt_zero (w : Fin 0 → Fin N) : treePt r a Q 0 w = 0 := by rfl
/-- Inductive step formula for `treePt` at generation `n + 1`. -/
theorem treePt_succ (n : ℕ) (w : Fin (n + 1) → Fin N) :
    treePt r a Q (n + 1) w = treePt r a Q n (Fin.init w) +
      a n (Fin.init w) * r ^ n * Q n (Fin.init w) (chebNode N (w (Fin.last n))) := by rfl
/-- Child-extension formula for `treePt` along `Fin.snoc`. -/
@[simp] theorem treePt_snoc (n : ℕ) (p : Fin n → Fin N) (j : Fin N) :
    treePt r a Q (n + 1) (Fin.snoc p j) =
      treePt r a Q n p + a n p * r ^ n * Q n p (chebNode N j) := by simp [treePt_succ]

/-- Complex embedding of `treePt r a Q n w`. -/
noncomputable def treePtℂ (n : ℕ) (w : Fin n → Fin N) : ℂ := (treePt r a Q n w : ℂ)
/-- Definitional formula for `treePtℂ`. -/
theorem treePtℂ_def (n : ℕ) : treePtℂ r a Q n = fun w ↦ (treePt r a Q n w : ℂ) := by rfl
/-- Evaluation of `treePtℂ` as a real coercion into `ℂ`. -/
@[simp] theorem treePtℂ_apply (n : ℕ) (w : Fin n → Fin N) :
    treePtℂ r a Q n w = (treePt r a Q n w : ℂ) := by rfl

/-- The generation-`n` planar point set $K_n \subseteq \mathbb{R} \subset \mathbb{C}$. -/
noncomputable def treeLevelSetℂ (n : ℕ) : Set ℂ := Set.range (treePtℂ r a Q n)
/-- Definitional formula for `treeLevelSetℂ`. -/
theorem treeLevelSetℂ_def (n : ℕ) : treeLevelSetℂ r a Q n = Set.range (treePtℂ r a Q n) := by rfl

/-- Limiting real coordinate along an infinite symbolic word `ω : ℕ → Fin N`. -/
noncomputable def treeLimitMap (ω : ℕ → Fin N) : ℝ :=
  limUnder atTop fun n ↦ treePt r a Q n (seqPrefix n ω)
/-- Definitional formula for `treeLimitMap`. -/
theorem treeLimitMap_def :
    treeLimitMap r a Q = fun ω ↦ limUnder atTop fun n ↦ treePt r a Q n (seqPrefix n ω) := by rfl

/-- Complex embedding of `treeLimitMap r a Q`. -/
noncomputable def treeLimitMapℂ (ω : ℕ → Fin N) : ℂ := (treeLimitMap r a Q ω : ℂ)
/-- Definitional formula for `treeLimitMapℂ`. -/
theorem treeLimitMapℂ_def : treeLimitMapℂ r a Q = fun ω ↦ (treeLimitMap r a Q ω : ℂ) := by rfl
/-- Evaluation of `treeLimitMapℂ` as a real coercion into `ℂ`. -/
@[simp] theorem treeLimitMapℂ_apply (ω : ℕ → Fin N) :
    treeLimitMapℂ r a Q ω = (treeLimitMap r a Q ω : ℂ) := by rfl

/-- The compact real limiting set $K \subseteq \mathbb{R}$. -/
noncomputable def treeLimitSet : Set ℝ := Set.range (treeLimitMap r a Q)
/-- Definitional formula for `treeLimitSet`. -/
theorem treeLimitSet_def : treeLimitSet r a Q = Set.range (treeLimitMap r a Q) := by rfl

/-- The compact planar limiting set $K \subseteq \mathbb{R} \subset \mathbb{C}$. -/
noncomputable def treeLimitSetℂ : Set ℂ := Set.range (treeLimitMapℂ r a Q)
/-- Definitional formula for `treeLimitSetℂ`. -/
theorem treeLimitSetℂ_def : treeLimitSetℂ r a Q = Set.range (treeLimitMapℂ r a Q) := by rfl
/-- `treeLimitSetℂ` is the real-line image of `treeLimitSet`. -/
theorem treeLimitSetℂ_eq_image_ofReal :
    treeLimitSetℂ r a Q = Complex.ofReal '' treeLimitSet r a Q := by
  ext z; simp [treeLimitSetℂ_def, treeLimitSet_def, treeLimitMapℂ_apply]
/-- Every point of `treeLimitSetℂ` lies on the real line (`z.im = 0`). -/
theorem im_eq_zero_of_mem_treeLimitSetℂ {z : ℂ} (hz : z ∈ treeLimitSetℂ r a Q) : z.im = 0 := by
  rcases hz with ⟨ω, rfl⟩; simp
/-- The limiting planar set `treeLimitSetℂ r a Q` is nonempty whenever `1 ≤ N`. -/
theorem treeLimitSetℂ_nonempty (hN : 1 ≤ N) : (treeLimitSetℂ r a Q).Nonempty :=
  ⟨treeLimitMapℂ r a Q (fun _ ↦ ⟨0, hN⟩), ⟨fun _ ↦ ⟨0, hN⟩, rfl⟩⟩

/-- Discrete generation-`n` probability measure $\mu_n = N^{-n} \sum_{w} \delta_{x(w)}$ on `ℂ`. -/
noncomputable def treeLevelMeasure (n : ℕ) : Measure ℂ :=
  ((N : ℝ≥0∞)⁻¹ ^ n) • ∑ w : Fin n → Fin N, Measure.dirac (treePtℂ r a Q n w)
/-- Definitional formula for `treeLevelMeasure`. -/
theorem treeLevelMeasure_def (n : ℕ) :
    treeLevelMeasure r a Q n =
      ((N : ℝ≥0∞)⁻¹ ^ n) • ∑ w : Fin n → Fin N, Measure.dirac (treePtℂ r a Q n w) := by rfl

/-- Limiting probability measure $\mu$ on `ℂ`, pushforward of the uniform Bernoulli measure on
`ℕ → Fin N` under `treeLimitMapℂ r a Q`. -/
noncomputable def treeLimitMeasure : Measure ℂ :=
  (Measure.infinitePi fun _ : ℕ ↦ ((N : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin N)))).map
    (treeLimitMapℂ r a Q)
/-- Definitional formula for `treeLimitMeasure`. -/
theorem treeLimitMeasure_def :
    treeLimitMeasure r a Q =
      (Measure.infinitePi fun _ : ℕ ↦ ((N : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin N)))).map
        (treeLimitMapℂ r a Q) := by rfl

/-- Discrete logarithmic potential $g_n(w) = N^{-n} \sum_{u \neq w} \log |x(w) - x(u)|$. -/
noncomputable def treeDiscretePotential (n : ℕ) (w : Fin n → Fin N) : ℝ :=
  ((N : ℝ) ^ n)⁻¹ * ∑ u ∈ Finset.univ.erase w, Real.log |treePt r a Q n w - treePt r a Q n u|
/-- Definitional formula for `treeDiscretePotential`. -/
theorem treeDiscretePotential_def (n : ℕ) (w : Fin n → Fin N) :
    treeDiscretePotential r a Q n w = ((N : ℝ) ^ n)⁻¹ *
      ∑ u ∈ Finset.univ.erase w, Real.log |treePt r a Q n w - treePt r a Q n u| := by rfl

/-- Under injectivity, `treeLevelMeasure` is the uniform Dirac average over `K_n`. -/
theorem treeLevelMeasure_eq_sum_image {n : ℕ} (hinj : Function.Injective (treePtℂ r a Q n)) :
    treeLevelMeasure r a Q n =
      ((N : ℝ≥0∞)⁻¹ ^ n) • ∑ z ∈ Finset.univ.image (treePtℂ r a Q n), Measure.dirac z := by
  rw [treeLevelMeasure_def, Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]

/-- Under injectivity, `treeDiscretePotential` equals the point-set sum over `K_n \ {x(w)}`. -/
theorem treeDiscretePotential_eq_sum_image {n : ℕ} (hinj : Function.Injective (treePt r a Q n))
    (w : Fin n → Fin N) :
    treeDiscretePotential r a Q n w = ((N : ℝ) ^ n)⁻¹ *
      ∑ y ∈ (Finset.univ.image (treePt r a Q n)).erase (treePt r a Q n w),
        Real.log |treePt r a Q n w - y| := by
  rw [treeDiscretePotential_def, ← Finset.image_erase hinj,
    Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]

/-- `treeLevelMeasure r a Q n` is a probability measure whenever `1 ≤ N`. -/
theorem isProbabilityMeasure_treeLevelMeasure (hN : 1 ≤ N) (n : ℕ) :
    IsProbabilityMeasure (treeLevelMeasure r a Q n) := ⟨by
  rw [treeLevelMeasure_def, smul_apply, smul_eq_mul, sum_apply]
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
    mul_one, Nat.cast_pow, ← mul_pow, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (by omega))
      (ENNReal.natCast_ne_top N), one_pow]⟩

/-- Integration against `treeLevelMeasure r a Q n` is the uniform average over `Fin n → Fin N`. -/
theorem integral_treeLevelMeasure (n : ℕ) (f : ℂ → ℝ) :
    ∫ z, f z ∂(treeLevelMeasure r a Q n) =
      ((N : ℝ) ^ n)⁻¹ * ∑ w : Fin n → Fin N, f (treePtℂ r a Q n w) := by
  rw [treeLevelMeasure_def, integral_smul_measure, smul_eq_mul, ENNReal.toReal_pow,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, inv_pow,
    integral_finsetSum_measure (fun _ _ ↦ integrable_dirac (by simp))]
  exact congrArg _ (Finset.sum_congr rfl fun w _ ↦ integral_dirac f (treePtℂ r a Q n w))

end TreeObjects

/-- Nearest-common-ancestor shell $\mathcal{Y}_\ell(w)$ at generation `n`
(`∅` unless `1 ≤ ℓ ≤ n`). -/
def ncaShell {N n : ℕ} (w : Fin n → Fin N) (ℓ : ℕ) : Finset (Fin n → Fin N) :=
  if h : 1 ≤ ℓ ∧ ℓ ≤ n then
    Finset.univ.filter fun u ↦
      (∀ i : Fin n, i.1 < n - ℓ → u i = w i) ∧ u ⟨n - ℓ, by omega⟩ ≠ w ⟨n - ℓ, by omega⟩
  else ∅
/-- Definitional formula for `ncaShell`. -/
theorem ncaShell_def {N n : ℕ} (w : Fin n → Fin N) (ℓ : ℕ) :
    ncaShell w ℓ = if h : 1 ≤ ℓ ∧ ℓ ≤ n then
        Finset.univ.filter fun u ↦
          (∀ i : Fin n, i.1 < n - ℓ → u i = w i) ∧ u ⟨n - ℓ, by omega⟩ ≠ w ⟨n - ℓ, by omega⟩
      else ∅ := by rfl
/-- Membership characterization for `ncaShell w ℓ` when `1 ≤ ℓ ≤ n`. -/
theorem mem_ncaShell_iff {N n ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓn : ℓ ≤ n) {w u : Fin n → Fin N} :
    u ∈ ncaShell w ℓ ↔
      (∀ i : Fin n, i.1 < n - ℓ → u i = w i) ∧ u ⟨n - ℓ, by omega⟩ ≠ w ⟨n - ℓ, by omega⟩ := by
  simp [ncaShell_def, hℓ1, hℓn]

/-- Distinct nearest-common-ancestor shells of `w` are pairwise disjoint. -/
theorem pairwise_disjoint_ncaShell {N n : ℕ} (w : Fin n → Fin N) :
    Pairwise fun ℓ₁ ℓ₂ ↦ Disjoint (ncaShell w ℓ₁) (ncaShell w ℓ₂) := by
  intro ℓ₁ ℓ₂ hne; rw [Finset.disjoint_left]; intro u hu1 hu2
  by_cases h1 : 1 ≤ ℓ₁ ∧ ℓ₁ ≤ n; swap; · simp [ncaShell_def, h1] at hu1
  by_cases h2 : 1 ≤ ℓ₂ ∧ ℓ₂ ≤ n; swap; · simp [ncaShell_def, h2] at hu2
  rw [mem_ncaShell_iff h1.1 h1.2] at hu1; rw [mem_ncaShell_iff h2.1 h2.2] at hu2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hu2.2 (hu1.1 ⟨n - ℓ₂, by omega⟩ (show n - ℓ₂ < n - ℓ₁ by omega))
  · exact hu1.2 (hu2.1 ⟨n - ℓ₁, by omega⟩ (show n - ℓ₁ < n - ℓ₂ by omega))

/-- The shells `ncaShell w ℓ` (`1 ≤ ℓ ≤ n`) partition `Finset.univ.erase w`. -/
theorem erase_univ_eq_biUnion_ncaShell {N n : ℕ} (w : Fin n → Fin N) :
    Finset.univ.erase w = (Finset.Icc 1 n).biUnion (ncaShell w) := by
  ext u
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_biUnion, Finset.mem_Icc]
  refine ⟨fun huw ↦ ?_, fun ⟨ℓ, ⟨hℓ1, hℓn⟩, hu⟩ h ↦
    ((mem_ncaShell_iff hℓ1 hℓn).mp hu).2 (congrArg (fun f ↦ f ⟨n - ℓ, by omega⟩) h)⟩
  have hex : ∃ m : ℕ, ∃ hm : m < n, u ⟨m, hm⟩ ≠ w ⟨m, hm⟩ := by
    by_contra h; push Not at h; exact huw (funext fun i ↦ h i.1 i.2)
  classical
  let m := Nat.find hex; obtain ⟨hm_lt, hm_ne⟩ := Nat.find_spec hex
  exact ⟨n - m, ⟨by omega, by omega⟩, (mem_ncaShell_iff (by omega) (by omega)).mpr
    ⟨fun i hi ↦ by by_contra hne; exact Nat.find_min hex (show i.1 < m by omega) ⟨i.2, hne⟩,
     by simpa [show n - (n - m) = m by omega] using hm_ne⟩⟩

/-- Exact cardinality `#(ncaShell w ℓ) = (N - 1) * N ^ (ℓ - 1)` for `1 ≤ ℓ ≤ n`. -/
theorem card_ncaShell {N n ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓn : ℓ ≤ n) (w : Fin n → Fin N) :
    (ncaShell w ℓ).card = (N - 1) * N ^ (ℓ - 1) := by
  let idx : Fin n := ⟨n - ℓ, by omega⟩
  have hbij : (ncaShell w ℓ).card =
      (Finset.univ : Finset ({j : Fin N // j ≠ w idx} × (Fin (ℓ - 1) → Fin N))).card := by
    refine Finset.card_bij
      (fun u hu ↦ (⟨u idx, ((mem_ncaShell_iff hℓ1 hℓn).mp hu).2⟩,
        fun t : Fin (ℓ - 1) ↦ u ⟨n - ℓ + 1 + t.1, by omega⟩))
      (fun _ _ ↦ Finset.mem_univ _) (fun u₁ hu₁ u₂ hu₂ heq ↦ ?_) (fun ⟨⟨j, hj⟩, tail⟩ _ ↦ ?_)
    · have h1 := (mem_ncaShell_iff hℓ1 hℓn).mp hu₁; have h2 := (mem_ncaShell_iff hℓ1 hℓn).mp hu₂
      funext i; rcases lt_trichotomy i.1 (n - ℓ) with hlt | heq_i | hgt
      · rw [h1.1 i hlt, h2.1 i hlt]
      · simpa [show i = idx from Fin.ext heq_i] using congrArg (fun x ↦ x.1.1) heq
      · let t : Fin (ℓ - 1) := ⟨i.1 - (n - ℓ + 1), by omega⟩
        simpa [show (⟨n - ℓ + 1 + t.1, by omega⟩ : Fin n) = i from Fin.ext (by simp [t]; omega)]
          using congrFun (congrArg Prod.snd heq) t
    · let u : Fin n → Fin N := fun i ↦ if hlt : i.1 < n - ℓ then w i
        else if heq_i : i.1 = n - ℓ then j else tail ⟨i.1 - (n - ℓ + 1), by omega⟩
      refine ⟨u, (mem_ncaShell_iff hℓ1 hℓn).mpr
        ⟨fun i hi ↦ by simp [u, hi], by simp [u, idx, hj]⟩,
        Prod.ext (Subtype.ext (by simp [u, idx])) (funext fun t ↦ ?_)⟩
      simp only [u, show ¬ (n - ℓ + 1 + t.1 < n - ℓ) by omega,
        show ¬ (n - ℓ + 1 + t.1 = n - ℓ) by omega, ↓reduceDIte]
      exact congrArg tail (Fin.ext (by dsimp; omega))
  rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_subtype_compl, Fintype.card_fin,
    Fintype.card_unique, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

end Definitions

/-! ### Section 2: Thresholds, Separation (`eqn:nca`), Hausdorff Limit, and Ahlfors Regularity -/

section TreeAnalysis

/-- Positive absolute constant witnessing `abs_chebNode_sub_ge`. -/
noncomputable def chebGapConst : ℝ := Classical.choose abs_chebNode_sub_ge
/-- Definitional formula for `chebGapConst`. -/
theorem chebGapConst_def : chebGapConst = Classical.choose abs_chebNode_sub_ge := by rfl
/-- `chebGapConst` is strictly positive. -/
theorem chebGapConst_pos : 0 < chebGapConst := (Classical.choose_spec abs_chebNode_sub_ge).1
/-- Chebyshev node gap lower bound with explicit constant `chebGapConst`. -/
theorem abs_chebNode_sub_ge_chebGapConst {N : ℕ} (hN : 2 ≤ N) (j k : Fin N) :
    chebGapConst * max (Real.sin (chebAngle N j)) (Real.sin (chebAngle N k)) *
        (|(j : ℝ) - (k : ℝ)| / N) ≤ |chebNode N j - chebNode N k| :=
  (Classical.choose_spec abs_chebNode_sub_ge).2 hN j k

/-- Basic arithmetic identity `r = N ^ (-(1 / s))` from `N * r ^ s = 1`. -/
theorem r_eq_rpow_neg_inv {N : ℕ} (hN : 2 ≤ N) {s r : ℝ} (hs0 : 0 < s)
    (hr0 : 0 < r) (hr : (N : ℝ) * r ^ s = 1) : r = (N : ℝ) ^ (-(1 / s)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  rw [← show (r ^ s) ^ (1 / s) = r by
    rw [← Real.rpow_mul hr0.le, mul_one_div_cancel hs0.ne', Real.rpow_one],
    eq_inv_of_mul_eq_one_right hr, Real.inv_rpow hNpos.le, Real.rpow_neg hNpos.le]

/-- For `2 ≤ N`, `0 < s < 1 / 2`, and `N * r ^ s = 1`, we have `r ≤ (N : ℝ)⁻¹` and `r ≤ 1 / 2`. -/
theorem r_le_inv_and_half {N : ℕ} (hN : 2 ≤ N) {s r : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 2)
    (hr0 : 0 < r) (hr : (N : ℝ) * r ^ s = 1) : r ≤ (N : ℝ)⁻¹ ∧ r ≤ 1 / 2 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  rw [r_eq_rpow_neg_inv hN hs0 hr0 hr]
  have h2 : (2 : ℝ) < 1 / s := by rw [lt_div_iff₀ hs0]; linarith
  have hle : (N : ℝ) ^ (-(1 / s)) ≤ (N : ℝ)⁻¹ :=
    (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)).trans_eq (Real.rpow_neg_one (N : ℝ))
  exact ⟨hle, hle.trans (by rw [one_div]; exact inv_anti₀ two_pos (by exact_mod_cast hN))⟩

/-- For `0 < s < 1 / 2` and `0 < C₁`, every sufficiently large `N` satisfies
`48 * C₁ * N ^ 2 * r ≤ chebGapConst`. -/
theorem exists_tree_large_N {s C₁ : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 2) (hC₁ : 0 < C₁) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ {N : ℕ}, N₀ ≤ N → ∀ {r : ℝ}, 0 < r → (N : ℝ) * r ^ s = 1 →
      48 * C₁ * (N : ℝ) ^ 2 * r ≤ chebGapConst := by
  have hα : 0 < 1 / s - 2 := by linarith [(lt_div_iff₀ hs0).mpr (by linarith : 2 * s < 1)]
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    (((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      (48 * C₁ / chebGapConst))
  refine ⟨max M 2, le_max_right M 2, fun {N} hN {r} hr0 hr ↦ ?_⟩
  have hN2 : 2 ≤ N := (le_max_right M 2).trans hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hmul : (N : ℝ) ^ 2 * r = ((N : ℝ) ^ (1 / s - 2))⁻¹ := by
    rw [r_eq_rpow_neg_inv hN2 hs0 hr0 hr, ← Real.rpow_natCast (N : ℝ) 2,
      ← Real.rpow_add hNpos, ← Real.rpow_neg hNpos.le]; congr 1; push_cast; ring
  have hdiv : ((N : ℝ) ^ (1 / s - 2))⁻¹ ≤ chebGapConst / (48 * C₁) := by
    simpa [inv_div] using inv_anti₀ (div_pos (by positivity) chebGapConst_pos)
      (hM N ((le_max_left M 2).trans hN))
  rw [mul_assoc (48 * C₁), hmul]
  exact (mul_le_mul_of_nonneg_left hdiv (by positivity)).trans_eq (by field_simp [hC₁.ne'])

/-- Uniform upper bound `a n w ≤ C₁ * N` across all generations `n ≥ 0`. -/
theorem scale_le_C1_mul_N {N : ℕ} (hN : 1 ≤ N) {C₁ : ℝ} (hC₁ : 0 < C₁)
    {a : ∀ n, (Fin n → Fin N) → ℝ}
    (ha0 : ∀ w : Fin 0 → Fin N, a 0 w = 1) (ha_lo : ∀ n (w : Fin n → Fin N), 1 ≤ a n w)
    (ha_hi : ∀ k (w : Fin (k + 1) → Fin N),
      a (k + 1) w ≤ C₁ * (N : ℝ) * Real.sin (chebAngle N (w (Fin.last k))))
    (n : ℕ) (w : Fin n → Fin N) : a n w ≤ C₁ * (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  cases n with
  | zero => rw [ha0 w]; let w1 : Fin 1 → Fin N := fun _ ↦ ⟨0, hN⟩
            exact (ha_lo 1 w1).trans ((ha_hi 0 w1).trans
              (mul_le_of_le_one_right (by positivity) (Real.sin_le_one _)))
  | succ k => exact (ha_hi k w).trans (mul_le_of_le_one_right (by positivity) (Real.sin_le_one _))

private noncomputable def uniformFinMeasure (N : ℕ) : Measure (Fin N) :=
  (N : ℝ≥0∞)⁻¹ • Measure.count
private lemma isProbabilityMeasure_uniformFinMeasure {N : ℕ} (hN : 1 ≤ N) :
    IsProbabilityMeasure (uniformFinMeasure N) := ⟨by
  rw [uniformFinMeasure, smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin, ENat.toENNReal_coe,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top N)]⟩

private noncomputable def symbolicBernoulliMeasure (N : ℕ) : Measure (ℕ → Fin N) :=
  Measure.infinitePi fun _ : ℕ ↦ uniformFinMeasure N
private lemma isProbabilityMeasure_symbolicBernoulliMeasure {N : ℕ} (hN : 1 ≤ N) :
    IsProbabilityMeasure (symbolicBernoulliMeasure N) := by
  have := isProbabilityMeasure_uniformFinMeasure hN; rw [symbolicBernoulliMeasure]; infer_instance

private def wordCyl {N n : ℕ} (w : Fin n → Fin N) : Set (ℕ → Fin N) := {ω | seqPrefix n ω = w}
private lemma measurableSet_wordCyl {N n : ℕ} (w : Fin n → Fin N) :
    MeasurableSet (wordCyl w) := by
  rw [show wordCyl w = ⋂ i : Fin n, (fun ω : ℕ → Fin N ↦ ω i.1) ⁻¹' {w i} by
    ext ω; simp [wordCyl, funext_iff, seqPrefix_apply]]
  exact MeasurableSet.iInter fun i ↦ (measurable_pi_apply i.1) (MeasurableSet.singleton _)

private lemma symbolicBernoulliMeasure_wordCyl {N n : ℕ} (hN : 1 ≤ N) (w : Fin n → Fin N) :
    symbolicBernoulliMeasure N (wordCyl w) = ((N : ℝ≥0∞)⁻¹) ^ n := by
  have := isProbabilityMeasure_uniformFinMeasure hN
  let I : Finset ℕ := Finset.range n
  let w' : (i : I) → Fin N := fun i ↦ w ⟨i.1, Finset.mem_range.mp i.2⟩
  let S : Set ((i : I) → Fin N) := {w'}
  have hcyl : wordCyl w = MeasureTheory.cylinder I S := by
    ext ω
    simp only [wordCyl, Set.mem_ofPred_eq, MeasureTheory.mem_cylinder, S, mem_singleton_iff,
      Finset.restrict_def, funext_iff, seqPrefix_apply]
    exact ⟨fun h i ↦ h ⟨i.1, Finset.mem_range.mp i.2⟩,
      fun h i ↦ h ⟨i.1, Finset.mem_range.mpr i.2⟩⟩
  have hmS : MeasurableSet S := MeasurableSet.singleton w'
  rw [symbolicBernoulliMeasure, hcyl,
    Measure.infinitePi_cylinder (fun _ ↦ uniformFinMeasure N) hmS,
    show S = Set.univ.pi fun i : I ↦ {w' i} by ext f; simp [S, funext_iff], Measure.pi_pi]
  simp [I, uniformFinMeasure]

private lemma treeLimitMeasure_eq_map {N : ℕ} (r : ℝ) (a : ∀ n, (Fin n → Fin N) → ℝ)
    (Q : ∀ n, (Fin n → Fin N) → ℝ → ℝ) :
    treeLimitMeasure r a Q = (symbolicBernoulliMeasure N).map (treeLimitMapℂ r a Q) := by rfl

private lemma treeLevelMeasure_eq_map {N : ℕ} (hN : 1 ≤ N) (r : ℝ)
    (a : ∀ n, (Fin n → Fin N) → ℝ) (Q : ∀ n, (Fin n → Fin N) → ℝ → ℝ) (n : ℕ) :
    treeLevelMeasure r a Q n =
      (symbolicBernoulliMeasure N).map (fun ω ↦ treePtℂ r a Q n (seqPrefix n ω)) := by
  have hmeas : Measurable (fun ω : ℕ → Fin N ↦ treePtℂ r a Q n (seqPrefix n ω)) :=
    (measurable_of_finite (treePtℂ r a Q n)).comp
      (Measurable.of_eval fun i ↦ measurable_pi_apply i.1)
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply hmeas hs, treeLevelMeasure_def, smul_apply, smul_eq_mul, sum_apply]
  classical
  let F : Finset (Fin n → Fin N) := Finset.univ.filter fun w ↦ treePtℂ r a Q n w ∈ s
  have hpre : (fun ω ↦ treePtℂ r a Q n (seqPrefix n ω)) ⁻¹' s = ⋃ w ∈ F, wordCyl w := by
    ext ω
    simp only [mem_preimage, mem_iUnion, exists_prop, F, Finset.mem_filter, Finset.mem_univ,
      true_and, wordCyl, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨seqPrefix n ω, h, rfl⟩, fun ⟨w, hw, heq⟩ ↦ heq ▸ hw⟩
  have hdisj : Set.PairwiseDisjoint (F : Set (Fin n → Fin N)) wordCyl :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
  rw [hpre, measure_biUnion_finset hdisj (fun w _ ↦ measurableSet_wordCyl w),
    show ∑ w ∈ F, symbolicBernoulliMeasure N (wordCyl w) = ((N : ℝ≥0∞)⁻¹ ^ n) * (F.card : ℝ≥0∞) by
      simp [symbolicBernoulliMeasure_wordCyl hN, mul_comm]]
  congr 1; simp [F, Measure.dirac_apply' _ hs, Set.indicator_apply]

private lemma exists_mul_pow_lt {r A ε : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hε : 0 < ε) :
    ∃ m : ℕ, A * r ^ m < ε :=
  ((tendsto_order.mp (by simpa using
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).const_mul A)).2 ε hε).exists

private lemma dist_ofReal_eq (x y : ℝ) : dist (x : ℂ) (y : ℂ) = |x - y| := by
  rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

private lemma abs_log_sub_log_le {δ x y : ℝ} (hδ : 0 < δ) (hx : δ ≤ x) (hy : δ ≤ y) :
    |Real.log x - Real.log y| ≤ |x - y| / δ := by
  have h1 : ∀ {u v : ℝ}, δ ≤ u → δ ≤ v → Real.log u - Real.log v ≤ |u - v| / δ :=
    fun {u v} hu hv ↦ by
      have hv0 : 0 < v := hδ.trans_le hv
      by_cases huv : u ≤ v
      · exact (sub_nonpos.mpr (Real.log_le_log (hδ.trans_le hu) huv)).trans (by positivity)
      · push Not at huv
        calc Real.log u - Real.log v = Real.log (u / v) :=
              (Real.log_div (hδ.trans_le hu).ne' hv0.ne').symm
          _ ≤ (u - v) / v := (Real.log_le_sub_one_of_pos (div_pos (hδ.trans_le hu) hv0)).trans_eq
              (by field_simp [hv0.ne'])
          _ ≤ |u - v| / δ := (div_le_div_of_nonneg_left (by linarith) hδ hv).trans_eq
              (by rw [abs_of_pos (by linarith)])
  have h2 := h1 hy hx; rw [abs_sub_comm] at h2; exact abs_le.mpr ⟨by linarith, h1 hx hy⟩

section BoundedTree
variable {N : ℕ} (hN : 2 ≤ N) {s C₁ r : ℝ}
  (hs0 : 0 < s) (hs1 : s < 1 / 2) (hC₁ : 0 < C₁) (hr0 : 0 < r) (hr : (N : ℝ) * r ^ s = 1)
  {a : ∀ n, (Fin n → Fin N) → ℝ} {Q : ∀ n, (Fin n → Fin N) → ℝ → ℝ}
  (ha0 : ∀ w : Fin 0 → Fin N, a 0 w = 1)
  (ha_lo : ∀ n (w : Fin n → Fin N), 1 ≤ a n w)
  (ha_hi : ∀ k (w : Fin (k + 1) → Fin N),
    a (k + 1) w ≤ C₁ * (N : ℝ) * Real.sin (chebAngle N (w (Fin.last k))))
  (hQ_bdd : ∀ n (w : Fin n → Fin N) (j : Fin N), |Q n w (chebNode N j)| ≤ 2)

include hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd

/-- Tail displacement bound `|treePt n w - treePt m (wordPrefix h w)| ≤ 4 * C₁ * N * r ^ m`. -/
theorem abs_treePt_sub_prefix_le {m n : ℕ} (hmn : m ≤ n) (w : Fin n → Fin N) :
    |treePt r a Q n w - treePt r a Q m (wordPrefix hmn w)| ≤ 4 * C₁ * (N : ℝ) * r ^ m := by
  have hr_half := (r_le_inv_and_half hN hs0 hs1 hr0 hr).2
  have ha_ub := scale_le_C1_mul_N (by omega : 1 ≤ N) hC₁ ha0 ha_lo ha_hi
  suffices hstrong : ∀ d : ℕ, ∀ (w : Fin (m + d) → Fin N),
      |treePt r a Q (m + d) w - treePt r a Q m (wordPrefix (Nat.le_add_right m d) w)| ≤
        4 * C₁ * (N : ℝ) * r ^ m * (1 - r ^ d) by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    exact (hstrong d w).trans (mul_le_of_le_one_right (by positivity)
      (by linarith [pow_nonneg hr0.le d]))
  intro d; induction d with
  | zero => intro w; simp
  | succ d ih =>
    intro w
    have hstep : |treePt r a Q (m + d + 1) w - treePt r a Q (m + d) (Fin.init w)| ≤
        2 * C₁ * (N : ℝ) * r ^ (m + d) := by
      rw [treePt_succ, add_sub_cancel_left, abs_mul, abs_mul,
        abs_of_nonneg (zero_le_one.trans (ha_lo _ _)), abs_of_nonneg (pow_nonneg hr0.le _)]
      have := ha_ub (m + d) (Fin.init w)
      have := hQ_bdd (m + d) (Fin.init w) (w (Fin.last (m + d)))
      exact (by gcongr : _ ≤ (C₁ * (N : ℝ)) * r ^ (m + d) * 2).trans_eq (by ring)
    calc |treePt r a Q (m + d + 1) w -
            treePt r a Q m (wordPrefix (Nat.le_add_right m (d + 1)) w)|
        ≤ 2 * C₁ * (N : ℝ) * r ^ (m + d) + 4 * C₁ * (N : ℝ) * r ^ m * (1 - r ^ d) :=
          (abs_sub_le _ (treePt r a Q (m + d) (Fin.init w)) _).trans
            (add_le_add hstep (ih (Fin.init w)))
      _ = 4 * C₁ * (N : ℝ) * r ^ m * (1 - r ^ d / 2) := by rw [pow_add]; ring
      _ ≤ 4 * C₁ * (N : ℝ) * r ^ m * (1 - r ^ (d + 1)) := by
          gcongr; rw [pow_succ]; nlinarith [pow_nonneg hr0.le d]

/-- Uniform radius bound `|treePt r a Q n w| ≤ 4 * C₁ * N`. -/
theorem abs_treePt_le (n : ℕ) (w : Fin n → Fin N) : |treePt r a Q n w| ≤ 4 * C₁ * (N : ℝ) := by
  simpa using abs_treePt_sub_prefix_le hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd
    (Nat.zero_le n) w

/-- Sharper tail bound retaining `\sin \theta_{w_m}` at the branching generation. -/
theorem abs_treePt_sub_prefix_le_mul_sin {m n : ℕ} (hmn : m + 1 ≤ n) (w : Fin n → Fin N) :
    |treePt r a Q n w - treePt r a Q (m + 1) (wordPrefix hmn w)| ≤
      6 * C₁ * (N : ℝ) * r ^ (m + 1) * Real.sin (chebAngle N (w ⟨m, by omega⟩)) := by
  have hN1 : 1 ≤ N := by omega
  have hsin_nn : 0 ≤ Real.sin (chebAngle N (w ⟨m, by omega⟩)) := (sin_chebAngle_pos hN1 _).le
  have hsin_ge : r ≤ Real.sin (chebAngle N (w ⟨m, by omega⟩)) :=
    (r_le_inv_and_half hN hs0 hs1 hr0 hr).1.trans (sin_chebAngle_ge_inv hN1 _)
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · simp only [wordPrefix_refl, sub_self, abs_zero]; positivity
  · let u1 := wordPrefix hmn w; let u2 := wordPrefix hlt w
    have hstep1 : |treePt r a Q (m + 2) u2 - treePt r a Q (m + 1) u1| ≤
        2 * C₁ * (N : ℝ) * r ^ (m + 1) * Real.sin (chebAngle N (w ⟨m, by omega⟩)) := by
      have hi : Fin.init u2 = u1 := rfl
      rw [treePt_succ, hi, add_sub_cancel_left, abs_mul, abs_mul,
        abs_of_nonneg (zero_le_one.trans (ha_lo _ _)), abs_of_nonneg (pow_nonneg hr0.le _)]
      have h1 : a (m + 1) u1 ≤ C₁ * (N : ℝ) * Real.sin (chebAngle N (w ⟨m, by omega⟩)) := by
        simpa [u1, wordPrefix_apply, Fin.last] using ha_hi m u1
      have h2 := hQ_bdd (m + 1) u1 (u2 (Fin.last (m + 1)))
      exact (by gcongr : _ ≤ (C₁ * (N : ℝ) * Real.sin (chebAngle N (w ⟨m, by omega⟩))) *
        r ^ (m + 1) * 2).trans_eq (by ring)
    have htail : |treePt r a Q n w - treePt r a Q (m + 2) u2| ≤ 4 * C₁ * (N : ℝ) * r ^ (m + 2) :=
      abs_treePt_sub_prefix_le hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd hlt w
    have hmul : 4 * C₁ * (N : ℝ) * r ^ (m + 2) ≤
        4 * C₁ * (N : ℝ) * r ^ (m + 1) * Real.sin (chebAngle N (w ⟨m, by omega⟩)) := by
      rw [pow_succ, ← mul_assoc]; gcongr
    linarith [abs_sub_le (treePt r a Q n w) (treePt r a Q (m + 2) u2) (treePt r a Q (m + 1) u1)]

/-- Along every infinite word `ω`, `treePt r a Q n (seqPrefix n ω)` converges to
`treeLimitMap r a Q ω`. -/
theorem tendsto_treePt_seqPrefix (ω : ℕ → Fin N) :
    Tendsto (fun n ↦ treePt r a Q n (seqPrefix n ω)) atTop (𝓝 (treeLimitMap r a Q ω)) := by
  have hr_half := (r_le_inv_and_half hN hs0 hs1 hr0 hr).2
  have hcauchy : CauchySeq (fun n ↦ treePt r a Q n (seqPrefix n ω)) := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨M, hM⟩ := exists_mul_pow_lt (A := 4 * C₁ * (N : ℝ)) hr0 (by linarith) (half_pos hε)
    refine ⟨M, fun m hm n hn ↦ ?_⟩; rw [Real.dist_eq]
    have h1 := abs_treePt_sub_prefix_le hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd hm
      (seqPrefix m ω)
    have h2 := abs_treePt_sub_prefix_le hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd hn
      (seqPrefix n ω)
    rw [wordPrefix_seqPrefix] at h1 h2
    have h3 := abs_sub_le (treePt r a Q m (seqPrefix m ω)) (treePt r a Q M (seqPrefix M ω))
      (treePt r a Q n (seqPrefix n ω))
    rw [abs_sub_comm (treePt r a Q M (seqPrefix M ω))] at h3; linarith
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  rwa [show treeLimitMap r a Q ω = L by simpa [treeLimitMap_def] using hL.limUnder_eq]

/-- Uniform approximation `|treeLimitMap ω - treePt m (seqPrefix m ω)| ≤ 4 * C₁ * N * r ^ m`. -/
theorem abs_treeLimitMap_sub_treePt_le (m : ℕ) (ω : ℕ → Fin N) :
    |treeLimitMap r a Q ω - treePt r a Q m (seqPrefix m ω)| ≤ 4 * C₁ * (N : ℝ) * r ^ m :=
  le_of_tendsto ((tendsto_treePt_seqPrefix hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd ω).sub
    tendsto_const_nhds).abs (Filter.eventually_atTop.mpr ⟨m, fun n hmn ↦
      abs_treePt_sub_prefix_le hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd hmn (seqPrefix n ω)⟩)

/-- Uniform radius bound `|treeLimitMap r a Q ω| ≤ 4 * C₁ * N`. -/
theorem abs_treeLimitMap_le (ω : ℕ → Fin N) : |treeLimitMap r a Q ω| ≤ 4 * C₁ * (N : ℝ) := by
  simpa using abs_treeLimitMap_sub_treePt_le hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd 0 ω

/-- Upper bound `|treeLimitMap ω - treeLimitMap η| ≤ 8 * C₁ * N * r ^ m` when `ω, η` agree on
coordinates `< m`. -/
theorem abs_treeLimitMap_sub_le_of_agree {m : ℕ} {ω η : ℕ → Fin N}
    (hagree : ∀ i < m, ω i = η i) :
    |treeLimitMap r a Q ω - treeLimitMap r a Q η| ≤ 8 * C₁ * (N : ℝ) * r ^ m := by
  have h1 := abs_treeLimitMap_sub_treePt_le hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd m ω
  have h2 := abs_treeLimitMap_sub_treePt_le hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd m η
  rw [show seqPrefix m ω = seqPrefix m η from funext fun i ↦ hagree i.1 i.2] at h1
  have h3 := abs_sub_le (treeLimitMap r a Q ω) (treePt r a Q m (seqPrefix m η))
    (treeLimitMap r a Q η)
  rw [abs_sub_comm (treePt r a Q m (seqPrefix m η))] at h3; linarith

/-- Continuity of `treeLimitMap r a Q` on `ℕ → Fin N`. -/
theorem continuous_treeLimitMap : Continuous (treeLimitMap r a Q) := by
  have hr_half := (r_le_inv_and_half hN hs0 hs1 hr0 hr).2
  rw [continuous_iff_continuousAt]; intro ω; rw [Metric.continuousAt_iff']; intro ε hε
  obtain ⟨m, hm⟩ := exists_mul_pow_lt (A := 8 * C₁ * (N : ℝ)) hr0 (by linarith) hε
  let U : Set (ℕ → Fin N) := ⋂ i ∈ Finset.range m, (fun η : ℕ → Fin N ↦ η i) ⁻¹' {ω i}
  have hU : IsOpen U :=
    isOpen_biInter_finset fun i _ ↦ (isOpen_discrete _).preimage (continuous_apply i)
  filter_upwards [hU.mem_nhds (by simp [U])] with η hη
  rw [Real.dist_eq]
  exact (abs_treeLimitMap_sub_le_of_agree hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd
    fun i hi ↦ by simpa using mem_iInter₂.mp hη i (Finset.mem_range.mpr hi)).trans_lt hm

/-- Continuity of `treeLimitMapℂ r a Q` on `ℕ → Fin N`. -/
theorem continuous_treeLimitMapℂ : Continuous (treeLimitMapℂ r a Q) :=
  Complex.continuous_ofReal.comp
    (continuous_treeLimitMap hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd)

/-- Compactness of the planar limiting set `treeLimitSetℂ r a Q`. -/
theorem isCompact_treeLimitSetℂ : IsCompact (treeLimitSetℂ r a Q) :=
  treeLimitSetℂ_def r a Q ▸
    isCompact_range (continuous_treeLimitMapℂ hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd)

/-- Quantitative Hausdorff distance bound between `K_n` and `K` in `ℂ`. -/
theorem hausdorffDist_treeLevelSetℂ_le (n : ℕ) :
    Metric.hausdorffDist (treeLevelSetℂ r a Q n) (treeLimitSetℂ r a Q) ≤
      4 * C₁ * (N : ℝ) * r ^ n := by
  rw [treeLevelSetℂ_def, treeLimitSetℂ_def]
  refine Metric.hausdorffDist_le_of_mem_dist (by positivity) ?_ ?_
  · rintro _ ⟨w, rfl⟩
    let ω : ℕ → Fin N := fun i ↦ if hi : i < n then w ⟨i, hi⟩ else ⟨0, by omega⟩
    refine ⟨treeLimitMapℂ r a Q ω, ⟨ω, rfl⟩, ?_⟩
    rw [treePtℂ_apply, treeLimitMapℂ_apply, dist_ofReal_eq, abs_sub_comm,
      ← (funext fun i ↦ by simp [seqPrefix_apply, ω, i.2] : seqPrefix n ω = w)]
    exact abs_treeLimitMap_sub_treePt_le hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd n ω
  · rintro _ ⟨ω, rfl⟩
    refine ⟨treePtℂ r a Q n (seqPrefix n ω), ⟨seqPrefix n ω, rfl⟩, ?_⟩
    rw [treeLimitMapℂ_apply, treePtℂ_apply, dist_ofReal_eq]
    exact abs_treeLimitMap_sub_treePt_le hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd n ω

/-- Hausdorff convergence `K_n → K` in `ℂ`. -/
theorem tendsto_hausdorffDist_treeLevelSetℂ :
    Tendsto (fun n ↦ Metric.hausdorffDist (treeLevelSetℂ r a Q n) (treeLimitSetℂ r a Q))
      atTop (𝓝 0) :=
  squeeze_zero (fun _ ↦ Metric.hausdorffDist_nonneg)
    (hausdorffDist_treeLevelSetℂ_le hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd)
    (by have := (r_le_inv_and_half hN hs0 hs1 hr0 hr).2
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le (by linarith)).const_mul
          (4 * C₁ * (N : ℝ)))

/-- `treeLimitMeasure r a Q` is a probability measure on `ℂ`. -/
theorem isProbabilityMeasure_treeLimitMeasure :
    IsProbabilityMeasure (treeLimitMeasure r a Q) := ⟨by
  have := isProbabilityMeasure_symbolicBernoulliMeasure (by omega : 1 ≤ N)
  rw [treeLimitMeasure_eq_map,
    Measure.map_apply (continuous_treeLimitMapℂ hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi
      hQ_bdd).measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- `treeLimitMeasure r a Q` assigns zero measure to `(treeLimitSetℂ r a Q)ᶜ`. -/
theorem treeLimitMeasure_compl_eq_zero : treeLimitMeasure r a Q (treeLimitSetℂ r a Q)ᶜ = 0 := by
  have hK := isCompact_treeLimitSetℂ hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd
  rw [treeLimitMeasure_eq_map, Measure.map_apply (continuous_treeLimitMapℂ hN hs0 hs1 hC₁ hr0 hr
    ha0 ha_lo ha_hi hQ_bdd).measurable hK.isClosed.isOpen_compl.measurableSet,
    show treeLimitMapℂ r a Q ⁻¹' (treeLimitSetℂ r a Q)ᶜ = ∅ by ext ω; simp [treeLimitSetℂ_def],
    measure_empty]

/-- The topological support of `treeLimitMeasure r a Q` equals `treeLimitSetℂ r a Q`. -/
theorem support_treeLimitMeasure_eq :
    Measure.support (treeLimitMeasure r a Q) = treeLimitSetℂ r a Q := by
  have hK := isCompact_treeLimitSetℂ hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd
  have hcont := continuous_treeLimitMapℂ hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd
  have hr_half := (r_le_inv_and_half hN hs0 hs1 hr0 hr).2
  refine Subset.antisymm (Measure.support_subset_of_isClosed hK.isClosed (mem_ae_iff.mpr
    (treeLimitMeasure_compl_eq_zero hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd))) ?_
  rintro _ ⟨ω, rfl⟩; rw [Measure.mem_support_iff_forall]; intro U hU
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨m, hm⟩ := exists_mul_pow_lt (A := 8 * C₁ * (N : ℝ)) hr0 (by linarith) hρ
  have hsub : wordCyl (seqPrefix m ω) ⊆
      treeLimitMapℂ r a Q ⁻¹' Metric.ball (treeLimitMapℂ r a Q ω) ρ := fun η hη ↦ by
    rw [mem_preimage, Metric.mem_ball, treeLimitMapℂ_apply, treeLimitMapℂ_apply, dist_ofReal_eq]
    exact (abs_treeLimitMap_sub_le_of_agree hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd
      fun i hi ↦ by simpa [seqPrefix_apply] using congrFun hη ⟨i, hi⟩).trans_lt hm
  have hpos : (0 : ℝ≥0∞) < symbolicBernoulliMeasure N (wordCyl (seqPrefix m ω)) := by
    rw [symbolicBernoulliMeasure_wordCyl (by omega)]
    exact pos_iff_ne_zero.mpr (pow_ne_zero m (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top N)))
  refine hpos.trans_le ((?_ : _ ≤ treeLimitMeasure r a Q (Metric.ball _ ρ)).trans
    (measure_mono hball))
  rw [treeLimitMeasure_eq_map, Measure.map_apply hcont.measurable measurableSet_ball]
  exact measure_mono hsub

/-- Weak convergence on test functions: for every `f : ℂ →ᵇ ℝ`, `∫ f dμ_n → ∫ f dμ`. -/
theorem tendsto_integral_treeLevelMeasure (f : BoundedContinuousFunction ℂ ℝ) :
    Tendsto (fun n ↦ ∫ z, f z ∂(treeLevelMeasure r a Q n)) atTop
      (𝓝 (∫ z, f z ∂(treeLimitMeasure r a Q))) := by
  have hN1 : 1 ≤ N := by omega
  have := isProbabilityMeasure_symbolicBernoulliMeasure hN1
  have hcont_lim := continuous_treeLimitMapℂ hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd
  have hmeas_n : ∀ n, Measurable (fun ω : ℕ → Fin N ↦ treePtℂ r a Q n (seqPrefix n ω)) := fun n ↦
    (measurable_of_finite (treePtℂ r a Q n)).comp
      (Measurable.of_eval fun i ↦ measurable_pi_apply i.1)
  have hlhs : (fun n ↦ ∫ z, f z ∂(treeLevelMeasure r a Q n)) =
      fun n ↦ ∫ ω, f (treePtℂ r a Q n (seqPrefix n ω)) ∂(symbolicBernoulliMeasure N) :=
    funext fun n ↦ by
      rw [treeLevelMeasure_eq_map hN1,
        integral_map (hmeas_n n).aemeasurable f.continuous.aestronglyMeasurable]
  rw [hlhs, treeLimitMeasure_eq_map,
    integral_map hcont_lim.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  exact tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
    (fun n ↦ (f.continuous.measurable.comp (hmeas_n n)).aestronglyMeasurable)
    (integrable_const ‖f‖)
    (fun n ↦ Filter.Eventually.of_forall fun ω ↦ f.norm_coe_le_norm _)
    (Filter.Eventually.of_forall fun ω ↦ (f.continuous.tendsto _).comp
      ((Complex.continuous_ofReal.tendsto _).comp
        (tendsto_treePt_seqPrefix hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd ω)))

/-- Weak convergence `μ_n ⇀ μ` as Borel probability measures on `ℂ`. -/
theorem tendsto_treeLevelProbMeasure :
    Tendsto (β := ProbabilityMeasure ℂ)
      (fun n ↦ ⟨treeLevelMeasure r a Q n,
        isProbabilityMeasure_treeLevelMeasure r a Q (by omega) n⟩)
      atTop (𝓝 ⟨treeLimitMeasure r a Q,
        isProbabilityMeasure_treeLimitMeasure hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd⟩) :=
  ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f ↦
    tendsto_integral_treeLevelMeasure hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd f

/-- Weak convergence `μ_n ⇀ μ` as finite Borel measures on `ℂ`. -/
theorem tendsto_treeLevelFiniteMeasure :
    Tendsto (β := FiniteMeasure ℂ)
      (fun n ↦ ⟨treeLevelMeasure r a Q n, by
        have := isProbabilityMeasure_treeLevelMeasure r a Q (by omega) n; infer_instance⟩)
      atTop (𝓝 ⟨treeLimitMeasure r a Q, by
        have := isProbabilityMeasure_treeLimitMeasure hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd
        infer_instance⟩) :=
  FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f ↦
    tendsto_integral_treeLevelMeasure hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd f

section SeparatedTree
variable (hsmall : 48 * C₁ * (N : ℝ) ^ 2 * r ≤ chebGapConst)
  (hQ_bilip : ∀ n (w : Fin n → Fin N) (j k : Fin N),
    |chebNode N j - chebNode N k| / 2 ≤ |Q n w (chebNode N j) - Q n w (chebNode N k)| ∧
      |Q n w (chebNode N j) - Q n w (chebNode N k)| ≤ 2 * |chebNode N j - chebNode N k|)

include hsmall hQ_bilip

/-- Sharp separation estimate on `ncaShell w ℓ` retaining `max (sin θ_j) (sin θ_k) / N`. -/
theorem treePt_sep_sharp {n ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓn : ℓ ≤ n) {w u : Fin n → Fin N}
    (hu : u ∈ ncaShell w ℓ) :
    (chebGapConst / 4) * r ^ (n - ℓ) *
        max (Real.sin (chebAngle N (w ⟨n - ℓ, by omega⟩)))
          (Real.sin (chebAngle N (u ⟨n - ℓ, by omega⟩))) / N ≤
        |treePt r a Q n w - treePt r a Q n u| ∧
      |treePt r a Q n w - treePt r a Q n u| ≤ 10 * C₁ * (N : ℝ) * r ^ (n - ℓ) := by
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1; have hcpos := chebGapConst_pos
  have hr_half := (r_le_inv_and_half hN hs0 hs1 hr0 hr).2
  set m : ℕ := n - ℓ; have hm1 : m + 1 ≤ n := by omega
  have hu' := (mem_ncaShell_iff hℓ1 hℓn).mp hu
  let p : Fin m → Fin N := wordPrefix (by omega) w
  have hp_u : wordPrefix (by omega) u = p := funext fun i ↦ hu'.1 (Fin.castLE (by omega) i) i.2
  let w1 := wordPrefix hm1 w; let u1 := wordPrefix hm1 u
  set j : Fin N := w ⟨m, by omega⟩; set k : Fin N := u ⟨m, by omega⟩
  set Msin : ℝ := max (Real.sin (chebAngle N j)) (Real.sin (chebAngle N k))
  have ⟨hMsin_nn, hMsin_le1⟩ : 0 ≤ Msin ∧ Msin ≤ 1 :=
    ⟨le_max_of_le_left (sin_chebAngle_pos hN1 j).le,
      max_le (Real.sin_le_one _) (Real.sin_le_one _)⟩
  have hsib_eq : |treePt r a Q (m + 1) w1 - treePt r a Q (m + 1) u1| =
      a m p * r ^ m * |Q m p (chebNode N j) - Q m p (chebNode N k)| := by
    rw [treePt_succ, treePt_succ, show Fin.init w1 = p from rfl, show Fin.init u1 = p from hp_u,
      show w1 (Fin.last m) = j from rfl, show u1 (Fin.last m) = k from rfl,
      show (treePt r a Q m p + a m p * r ^ m * Q m p (chebNode N j)) -
          (treePt r a Q m p + a m p * r ^ m * Q m p (chebNode N k)) =
          a m p * r ^ m * (Q m p (chebNode N j) - Q m p (chebNode N k)) by ring,
      abs_mul, abs_of_nonneg (mul_nonneg (zero_le_one.trans (ha_lo m p)) (pow_nonneg hr0.le m))]
  have hjk_ge1 : (1 : ℝ) ≤ |(j : ℝ) - (k : ℝ)| := by
    rcases lt_or_gt_of_ne (show (j : ℕ) ≠ (k : ℕ) from fun h ↦ hu'.2 (Fin.ext h.symm)) with h | h
    · rw [abs_of_neg (by linarith [show (j : ℝ) + 1 ≤ k by exact_mod_cast h])]
      linarith [show (j : ℝ) + 1 ≤ k by exact_mod_cast h]
    · rw [abs_of_nonneg (by linarith [show (k : ℝ) + 1 ≤ j by exact_mod_cast h])]
      linarith [show (k : ℝ) + 1 ≤ j by exact_mod_cast h]
  have hsib_lo : 2 * ((chebGapConst / 4) * r ^ m * Msin / N) ≤
      |treePt r a Q (m + 1) w1 - treePt r a Q (m + 1) u1| := by
    rw [hsib_eq]
    have hcheb : chebGapConst * Msin * (1 / N) ≤ |chebNode N j - chebNode N k| :=
      (by gcongr : chebGapConst * Msin * (1 / N) ≤
        chebGapConst * Msin * (|(j : ℝ) - (k : ℝ)| / N)).trans
        (abs_chebNode_sub_ge_chebGapConst hN j k)
    have hq_lo := (hQ_bilip m p j k).1; have ha1 := ha_lo m p
    calc 2 * ((chebGapConst / 4) * r ^ m * Msin / N)
        = 1 * r ^ m * (chebGapConst * Msin * (1 / N) / 2) := by ring
      _ ≤ a m p * r ^ m * (|chebNode N j - chebNode N k| / 2) := by gcongr
      _ ≤ a m p * r ^ m * |Q m p (chebNode N j) - Q m p (chebNode N k)| := by gcongr
  have hq_hi : |Q m p (chebNode N j) - Q m p (chebNode N k)| ≤ 4 := by
    have : |chebNode N j - chebNode N k| ≤ 2 := (abs_sub _ _).trans
      (by linarith [abs_chebNode_le_one j, abs_chebNode_le_one k])
    linarith [(hQ_bilip m p j k).2]
  have hsib_hi : |treePt r a Q (m + 1) w1 - treePt r a Q (m + 1) u1| ≤ 4 * C₁ * (N : ℝ) * r ^ m :=
    hsib_eq.trans_le ((by have := scale_le_C1_mul_N hN1 hC₁ ha0 ha_lo ha_hi m p; gcongr :
      _ ≤ (C₁ * (N : ℝ)) * r ^ m * 4).trans_eq (by ring))
  have htw := abs_treePt_sub_prefix_le_mul_sin hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd hm1 w
  have htu := abs_treePt_sub_prefix_le_mul_sin hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd hm1 u
  have htails : |treePt r a Q n w - treePt r a Q (m + 1) w1| +
      |treePt r a Q n u - treePt r a Q (m + 1) u1| ≤ 12 * C₁ * (N : ℝ) * r ^ (m + 1) * Msin := by
    have h1 : 6 * C₁ * (N : ℝ) * r ^ (m + 1) * Real.sin (chebAngle N j) ≤
        6 * C₁ * (N : ℝ) * r ^ (m + 1) * Msin := by gcongr; exact le_max_left _ _
    have h2 : 6 * C₁ * (N : ℝ) * r ^ (m + 1) * Real.sin (chebAngle N k) ≤
        6 * C₁ * (N : ℝ) * r ^ (m + 1) * Msin := by gcongr; exact le_max_right _ _
    linarith
  constructor
  · have h1 := abs_sub_le (treePt r a Q (m + 1) w1) (treePt r a Q n w) (treePt r a Q (m + 1) u1)
    rw [abs_sub_comm (treePt r a Q (m + 1) w1) (treePt r a Q n w)] at h1
    have hsmall_div : 12 * C₁ * (N : ℝ) * r ≤ chebGapConst / (4 * N) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    have htail_le : 12 * C₁ * (N : ℝ) * r ^ (m + 1) * Msin ≤
        (chebGapConst / 4) * r ^ m * Msin / N := by
      rw [pow_succ]; calc 12 * C₁ * (N : ℝ) * (r ^ m * r) * Msin
          = (12 * C₁ * (N : ℝ) * r) * (r ^ m * Msin) := by ring
        _ ≤ (chebGapConst / (4 * N)) * (r ^ m * Msin) := by gcongr
        _ = (chebGapConst / 4) * r ^ m * Msin / N := by field_simp [hNpos.ne']
    change (chebGapConst / 4) * r ^ m * Msin / N ≤ _
    linarith [abs_sub_le (treePt r a Q n w) (treePt r a Q n u) (treePt r a Q (m + 1) u1)]
  · have h2 := abs_sub_le (treePt r a Q (m + 1) w1) (treePt r a Q (m + 1) u1) (treePt r a Q n u)
    rw [abs_sub_comm (treePt r a Q (m + 1) u1) (treePt r a Q n u)] at h2
    have htail_hi : 12 * C₁ * (N : ℝ) * r ^ (m + 1) * Msin ≤ 6 * C₁ * (N : ℝ) * r ^ m := by
      rw [pow_succ]
      exact (by gcongr : _ ≤ 12 * C₁ * (N : ℝ) * (r ^ m * (1 / 2)) * 1).trans_eq (by ring)
    change _ ≤ 10 * C₁ * (N : ℝ) * r ^ m
    linarith [abs_sub_le (treePt r a Q n w) (treePt r a Q (m + 1) w1) (treePt r a Q n u)]

/-- Two-sided separation estimate on nearest-common-ancestor shells. -/
theorem treePt_sep_nca {n ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓn : ℓ ≤ n) {w u : Fin n → Fin N}
    (hu : u ∈ ncaShell w ℓ) :
    (chebGapConst / 4) * (N : ℝ) ^ (-2 : ℤ) * r ^ (n - ℓ) ≤
        |treePt r a Q n w - treePt r a Q n u| ∧
      |treePt r a Q n w - treePt r a Q n u| ≤ 10 * C₁ * (N : ℝ) * r ^ (n - ℓ) := by
  have hN1 : 1 ≤ N := Nat.le_of_succ_le hN; have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hcpos := chebGapConst_pos
  obtain ⟨hlo, hhi⟩ := treePt_sep_sharp hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi
    hQ_bdd hsmall hQ_bilip hℓ1 hℓn hu
  refine ⟨?_, hhi⟩
  have hsin : (N : ℝ)⁻¹ ≤ max (Real.sin (chebAngle N (w ⟨n - ℓ, by omega⟩)))
      (Real.sin (chebAngle N (u ⟨n - ℓ, by omega⟩))) :=
    le_max_of_le_left (sin_chebAngle_ge_inv hN1 _)
  calc (chebGapConst / 4) * (N : ℝ) ^ (-2 : ℤ) * r ^ (n - ℓ)
      = (chebGapConst / 4) * r ^ (n - ℓ) * (N : ℝ)⁻¹ / N := by
        rw [zpow_neg, zpow_two]; field_simp [hNpos.ne']
    _ ≤ (chebGapConst / 4) * r ^ (n - ℓ) *
          max (Real.sin (chebAngle N (w ⟨n - ℓ, by omega⟩)))
            (Real.sin (chebAngle N (u ⟨n - ℓ, by omega⟩))) / N := by gcongr
    _ ≤ |treePt r a Q n w - treePt r a Q n u| := hlo

/-- Injectivity of `treePt r a Q n` on `Fin n → Fin N`. -/
theorem treePt_inj (n : ℕ) : Function.Injective (treePt r a Q n) := by
  intro w u heq; by_contra hne
  have hu : u ∈ Finset.univ.erase w := Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ _⟩
  rw [erase_univ_eq_biUnion_ncaShell, Finset.mem_biUnion] at hu
  obtain ⟨ℓ, hℓ, hu_s⟩ := hu; rw [Finset.mem_Icc] at hℓ
  have hlo := (treePt_sep_nca hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd hsmall hQ_bilip
    hℓ.1 hℓ.2 hu_s).1
  rw [heq, sub_self, abs_zero] at hlo
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega); have hcpos := chebGapConst_pos
  linarith [show 0 < (chebGapConst / 4) * (N : ℝ) ^ (-2 : ℤ) * r ^ (n - ℓ) by positivity]

/-- Injectivity of `treePtℂ r a Q n` on `Fin n → Fin N`. -/
theorem treePtℂ_inj (n : ℕ) : Function.Injective (treePtℂ r a Q n) :=
  Complex.ofReal_injective.comp
    (treePt_inj hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd hsmall hQ_bilip n)

/-- Cardinality `#((ncaShell w ℓ).image (treePt r a Q n)) = (N - 1) * N ^ (ℓ - 1)`. -/
theorem card_image_ncaShell {n ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓn : ℓ ≤ n) (w : Fin n → Fin N) :
    ((ncaShell w ℓ).image (treePt r a Q n)).card = (N - 1) * N ^ (ℓ - 1) := by
  rw [Finset.card_image_of_injective _
    (treePt_inj hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd hsmall hQ_bilip n),
    card_ncaShell hℓ1 hℓn w]

/-- Two-sided symbolic separation for `treeLimitMap` on words first differing at index `m`. -/
theorem treeLimitMap_sep {m : ℕ} {ω η : ℕ → Fin N}
    (hagree : ∀ i < m, ω i = η i) (hdiff : ω m ≠ η m) :
    (chebGapConst / 4) * (N : ℝ) ^ (-2 : ℤ) * r ^ m ≤
        |treeLimitMap r a Q ω - treeLimitMap r a Q η| ∧
      |treeLimitMap r a Q ω - treeLimitMap r a Q η| ≤ 10 * C₁ * (N : ℝ) * r ^ m := by
  have ht := ((tendsto_treePt_seqPrefix hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd ω).sub
    (tendsto_treePt_seqPrefix hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd η)).abs
  have hev : ∀ n ≥ m + 1,
      (chebGapConst / 4) * (N : ℝ) ^ (-2 : ℤ) * r ^ m ≤
        |treePt r a Q n (seqPrefix n ω) - treePt r a Q n (seqPrefix n η)| ∧
      |treePt r a Q n (seqPrefix n ω) - treePt r a Q n (seqPrefix n η)| ≤
        10 * C₁ * (N : ℝ) * r ^ m := fun n hn ↦ by
    have hsub : n - (n - m) = m := by omega
    have hmem : seqPrefix n η ∈ ncaShell (seqPrefix n ω) (n - m) :=
      (mem_ncaShell_iff (by omega) (Nat.sub_le n m)).mpr ⟨fun i hi ↦ (hagree i.1 (by omega)).symm,
        by simpa [seqPrefix_apply, hsub] using hdiff.symm⟩
    simpa [hsub] using treePt_sep_nca hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd hsmall hQ_bilip
      (by omega) (Nat.sub_le n m) hmem
  exact ⟨ge_of_tendsto ht (Filter.eventually_atTop.mpr ⟨m + 1, fun n hn ↦ (hev n hn).1⟩),
    le_of_tendsto ht (Filter.eventually_atTop.mpr ⟨m + 1, fun n hn ↦ (hev n hn).2⟩)⟩

/-- Injectivity of `treeLimitMap r a Q` on `ℕ → Fin N`. -/
theorem treeLimitMap_inj : Function.Injective (treeLimitMap r a Q) := by
  intro ω η heq; by_contra hne
  have hex : ∃ m : ℕ, ω m ≠ η m := Function.ne_iff.mp hne; classical
  have hlo := (treeLimitMap_sep hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd hsmall hQ_bilip
    (fun i hi ↦ not_not.mp (Nat.find_min hex hi)) (Nat.find_spec hex)).1
  rw [heq, sub_self, abs_zero] at hlo
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega); have hcpos := chebGapConst_pos
  linarith [show 0 < (chebGapConst / 4) * (N : ℝ) ^ (-2 : ℤ) * r ^ Nat.find hex by positivity]

/-- Injectivity of `treeLimitMapℂ r a Q` on `ℕ → Fin N`. -/
theorem treeLimitMapℂ_inj : Function.Injective (treeLimitMapℂ r a Q) :=
  Complex.ofReal_injective.comp
    (treeLimitMap_inj hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd hsmall hQ_bilip)

/-- Quantitative `s`-Ahlfors regularity of `treeLimitMeasure r a Q` on `treeLimitSetℂ r a Q`
up to scale `20 * C₁ * N`. -/
theorem isAhlforsRegularUpTo_treeLimitMeasure :
    IsAhlforsRegularUpTo (treeLimitMeasure r a Q) s
      ((N : ℝ)⁻¹ * (10 * C₁ * (N : ℝ)) ^ (-s))
      (((chebGapConst / 4) * (N : ℝ) ^ (-2 : ℤ)) ^ (-s))
      (ENNReal.ofReal (20 * C₁ * (N : ℝ))) (treeLimitSetℂ r a Q) := by
  classical
  have hN1 : 1 ≤ N := Nat.le_of_succ_le hN; have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hcpos := chebGapConst_pos; have hr_half := (r_le_inv_and_half hN hs0 hs1 hr0 hr).2
  have hcont := continuous_treeLimitMapℂ hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd
  have hK := isCompact_treeLimitSetℂ hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd
  have := isProbabilityMeasure_treeLimitMeasure hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd
  have := isProbabilityMeasure_symbolicBernoulliMeasure hN1
  set A_lo : ℝ := (chebGapConst / 4) * (N : ℝ) ^ (-2 : ℤ); set A_hi : ℝ := 10 * C₁ * (N : ℝ)
  have ⟨hAlo_pos, hAhi_pos⟩ : 0 < A_lo ∧ 0 < A_hi := ⟨by positivity, by positivity⟩
  have hrpow_s : r ^ s = (N : ℝ)⁻¹ := eq_inv_of_mul_eq_one_right hr
  have hpow_rpow : ∀ k : ℕ, ((N : ℝ≥0∞)⁻¹) ^ k = ENNReal.ofReal ((r ^ k) ^ s) := fun k ↦ by
    rw [show (r ^ k) ^ s = ((N : ℝ)⁻¹) ^ k by
      rw [← Real.rpow_natCast r k, ← Real.rpow_mul hr0.le, mul_comm (k : ℝ) s,
        Real.rpow_mul hr0.le, hrpow_s, Real.rpow_natCast],
      ENNReal.ofReal_pow (inv_nonneg.mpr hNpos.le), ENNReal.ofReal_inv_of_pos hNpos,
      ENNReal.ofReal_natCast]
  refine ⟨hs0.le, by positivity, by positivity, ENNReal.ofReal_pos.mpr (by positivity), ?_⟩
  rintro _ ⟨ω, rfl⟩ ρ hρ hρR
  have hρ_lt : ρ < 2 * A_hi := by
    linarith [(ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 20 * C₁ * (N : ℝ))).mp hρR]
  have hbm : MeasurableSet (treeLimitSetℂ r a Q ∩ Metric.closedBall (treeLimitMapℂ r a Q ω) ρ) :=
    hK.isClosed.measurableSet.inter measurableSet_closedBall
  constructor
  · by_cases hρ_ge : A_hi ≤ ρ
    · have hsub : Set.univ ⊆ treeLimitMapℂ r a Q ⁻¹'
          (treeLimitSetℂ r a Q ∩ Metric.closedBall (treeLimitMapℂ r a Q ω) ρ) := fun η _ ↦
        ⟨⟨η, rfl⟩, Metric.mem_closedBall.mpr (by
          rw [treeLimitMapℂ_apply, treeLimitMapℂ_apply, dist_ofReal_eq]
          have h8 : |treeLimitMap r a Q η - treeLimitMap r a Q ω| ≤ 8 * C₁ * (N : ℝ) := by
            simpa using abs_treeLimitMap_sub_le_of_agree hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi
              hQ_bdd (m := 0) (fun _ hi ↦ absurd hi (Nat.not_lt_zero _))
          linarith)⟩
      rw [treeLimitMeasure_eq_map, Measure.map_apply hcont.measurable hbm,
        Set.univ_subset_iff.mp hsub, measure_univ]
      have hN_ge : (2 : ℝ) ^ s ≤ N :=
        ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith : s ≤ 1)
          ).trans_eq (Real.rpow_one 2)).trans (by exact_mod_cast hN)
      have hρs : ρ ^ s ≤ 2 ^ s * A_hi ^ s :=
        (Real.rpow_le_rpow hρ.le hρ_lt.le hs0.le).trans_eq (Real.mul_rpow zero_le_two hAhi_pos.le)
      refine (ENNReal.ofReal_le_ofReal ?_).trans_eq ENNReal.ofReal_one
      calc (N : ℝ)⁻¹ * A_hi ^ (-s) * ρ ^ s
          ≤ (N : ℝ)⁻¹ * A_hi ^ (-s) * (2 ^ s * A_hi ^ s) := by gcongr
        _ = (N : ℝ)⁻¹ * 2 ^ s := by
            rw [show (N : ℝ)⁻¹ * A_hi ^ (-s) * (2 ^ s * A_hi ^ s) =
              (N : ℝ)⁻¹ * 2 ^ s * (A_hi ^ (-s) * A_hi ^ s) by ring,
              ← Real.rpow_add hAhi_pos, neg_add_cancel, Real.rpow_zero, mul_one]
        _ ≤ (N : ℝ)⁻¹ * N := by gcongr
        _ = 1 := inv_mul_cancel₀ hNpos.ne'
    · push Not at hρ_ge
      have hex : ∃ k : ℕ, A_hi * r ^ k ≤ ρ :=
        let ⟨k, hk⟩ := exists_mul_pow_lt (A := A_hi) hr0 (by linarith) hρ; ⟨k, hk.le⟩
      let k := Nat.find hex; have hk_le : A_hi * r ^ k ≤ ρ := Nat.find_spec hex
      have hk_pos : 1 ≤ k := by
        by_contra h0; rw [show k = 0 by omega, pow_zero, mul_one] at hk_le; linarith
      have hk_prev : ρ < A_hi * r ^ (k - 1) := by
        by_contra hle; push Not at hle; exact Nat.find_min hex (by omega : k - 1 < k) hle
      have hsub : wordCyl (seqPrefix k ω) ⊆ treeLimitMapℂ r a Q ⁻¹'
          (treeLimitSetℂ r a Q ∩ Metric.closedBall (treeLimitMapℂ r a Q ω) ρ) := fun η hη ↦
        ⟨⟨η, rfl⟩, Metric.mem_closedBall.mpr (by
          rw [treeLimitMapℂ_apply, treeLimitMapℂ_apply, dist_ofReal_eq]
          exact (abs_treeLimitMap_sub_le_of_agree hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd
            fun i hi ↦ by simpa [seqPrefix_apply] using congrFun hη ⟨i, hi⟩).trans
            ((by have : 8 * C₁ * (N : ℝ) ≤ A_hi := by linarith
                 gcongr : 8 * C₁ * (N : ℝ) * r ^ k ≤ A_hi * r ^ k).trans hk_le))⟩
      have hrk_gt : r * (ρ / A_hi) < r ^ k := by
        rw [show r ^ k = r * r ^ (k - 1) by
          conv_lhs => rw [← Nat.sub_add_cancel hk_pos, pow_succ, mul_comm]]
        exact mul_lt_mul_of_pos_left ((div_lt_iff₀ hAhi_pos).mpr (by linarith)) hr0
      have hreal_le : (N : ℝ)⁻¹ * A_hi ^ (-s) * ρ ^ s ≤ (r ^ k) ^ s := by
        have : (r * (ρ / A_hi)) ^ s = (N : ℝ)⁻¹ * A_hi ^ (-s) * ρ ^ s := by
          rw [Real.mul_rpow hr0.le (by positivity), Real.div_rpow hρ.le hAhi_pos.le,
            hrpow_s, Real.rpow_neg hAhi_pos.le]; ring
        linarith [Real.rpow_le_rpow (by positivity) hrk_gt.le hs0.le]
      rw [treeLimitMeasure_eq_map, Measure.map_apply hcont.measurable hbm]
      exact (ENNReal.ofReal_le_ofReal hreal_le).trans
        ((symbolicBernoulliMeasure_wordCyl hN1 (seqPrefix k ω) ▸ hpow_rpow k).symm.trans_le
          (measure_mono hsub))
  · by_cases hρ_ge : A_lo ≤ ρ
    · refine ((measure_mono (Set.subset_univ _)).trans_eq measure_univ).trans
        (ENNReal.ofReal_one.symm.trans_le (ENNReal.ofReal_le_ofReal ?_))
      have := Real.rpow_le_rpow hAlo_pos.le hρ_ge hs0.le
      exact (by rw [← Real.rpow_add hAlo_pos, neg_add_cancel, Real.rpow_zero] :
        (1 : ℝ) = A_lo ^ (-s) * A_lo ^ s).trans_le (by gcongr)
    · push Not at hρ_ge
      have hex : ∃ m : ℕ, A_lo * r ^ m ≤ ρ :=
        let ⟨m, hm⟩ := exists_mul_pow_lt (A := A_lo) hr0 (by linarith) hρ; ⟨m, hm.le⟩
      let m := Nat.find hex; have hm_le : A_lo * r ^ m ≤ ρ := Nat.find_spec hex
      have hsub : treeLimitMapℂ r a Q ⁻¹'
          (treeLimitSetℂ r a Q ∩ Metric.closedBall (treeLimitMapℂ r a Q ω) ρ) ⊆
          wordCyl (seqPrefix m ω) := fun η hη ↦ by
        have hdist : |treeLimitMap r a Q ω - treeLimitMap r a Q η| ≤ ρ := by
          simpa [treeLimitMapℂ_apply, dist_ofReal_eq, abs_sub_comm] using
            Metric.mem_closedBall.mp hη.2
        rw [wordCyl, Set.mem_ofPred_eq]; funext i; by_contra hne
        have hex_d : ∃ d : ℕ, ω d ≠ η d := ⟨i.1, Ne.symm hne⟩
        have hsep : A_lo * r ^ Nat.find hex_d ≤ |treeLimitMap r a Q ω - treeLimitMap r a Q η| :=
          (treeLimitMap_sep hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd hsmall hQ_bilip
            (fun t ht ↦ not_not.mp (Nat.find_min hex_d ht)) (Nat.find_spec hex_d)).1
        have hgt : ρ < A_lo * r ^ Nat.find hex_d := by
          by_contra hle; push Not at hle
          exact Nat.find_min hex (lt_of_le_of_lt (Nat.find_min' hex_d (Ne.symm hne)) i.2) hle
        linarith
      have hreal_le : (r ^ m) ^ s ≤ A_lo ^ (-s) * ρ ^ s :=
        (Real.rpow_le_rpow (pow_nonneg hr0.le m)
          ((le_div_iff₀ hAlo_pos).mpr (mul_comm (r ^ m) A_lo ▸ hm_le)) hs0.le).trans_eq
          (by rw [Real.div_rpow hρ.le hAlo_pos.le, Real.rpow_neg hAlo_pos.le]; ring)
      rw [treeLimitMeasure_eq_map, Measure.map_apply hcont.measurable hbm]
      exact (measure_mono hsub).trans_eq (by rw [symbolicBernoulliMeasure_wordCyl hN1, hpow_rpow])
        |>.trans (ENNReal.ofReal_le_ofReal hreal_le)

/-- `treeLimitMeasure r a Q` is uniformly locally `s`-Ahlfors regular on `treeLimitSetℂ r a Q`. -/
theorem isUnifLocAhlforsRegularOn_treeLimitMeasure :
    IsUnifLocAhlforsRegularOn (treeLimitMeasure r a Q) s (treeLimitSetℂ r a Q) :=
  (isAhlforsRegularUpTo_treeLimitMeasure hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi
    hQ_bdd hsmall hQ_bilip).isUnifLocAhlforsRegularOn

/-- The compact limit set `treeLimitSetℂ r a Q` is an `s`-Ahlfors--David regular set. -/
theorem isAhlforsDavidRegularSet_treeLimitSetℂ :
    IsAhlforsDavidRegularSet s (treeLimitSetℂ r a Q) :=
  (isUnifLocAhlforsRegularOn_treeLimitMeasure hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi
    hQ_bdd hsmall hQ_bilip).isAhlforsDavidRegularSet

/-- `treeLimitMeasure r a Q` is globally `s`-Ahlfors regular on its support. -/
theorem isGloballyAhlforsRegularMeasure_treeLimitMeasure :
    IsGloballyAhlforsRegularMeasure (treeLimitMeasure r a Q) s := by
  have hN1 : 1 ≤ N := by omega
  have hreg := isAhlforsRegularUpTo_treeLimitMeasure hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi
    hQ_bdd hsmall hQ_bilip
  have hediam_pos : 0 < Metric.ediam (treeLimitSetℂ r a Q) := by
    let ω₀ : ℕ → Fin N := fun _ ↦ ⟨0, hN1⟩; let ω₁ : ℕ → Fin N := fun _ ↦ ⟨1, by omega⟩
    have hne : treeLimitMapℂ r a Q ω₀ ≠ treeLimitMapℂ r a Q ω₁ := fun heq ↦ by
      have := congrArg Fin.val (congrFun (treeLimitMapℂ_inj hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi
        hQ_bdd hsmall hQ_bilip heq) 0); simp [ω₀, ω₁] at this
    exact (edist_pos.mpr hne).trans_le (Metric.edist_le_ediam_of_mem ⟨ω₀, rfl⟩ ⟨ω₁, rfl⟩)
  have hediam_le : Metric.ediam (treeLimitSetℂ r a Q) ≤ ENNReal.ofReal (20 * C₁ * (N : ℝ)) :=
    Metric.ediam_le_of_forall_dist_le fun _ ⟨ω, hx⟩ _ ⟨η, hy⟩ ↦ by
      subst hx hy; rw [treeLimitMapℂ_apply, treeLimitMapℂ_apply, dist_ofReal_eq]
      have h8 : |treeLimitMap r a Q ω - treeLimitMap r a Q η| ≤ 8 * C₁ * (N : ℝ) := by
        simpa using abs_treeLimitMap_sub_le_of_agree hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi
          hQ_bdd (m := 0) (fun _ hi ↦ absurd hi (Nat.not_lt_zero _))
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1; nlinarith
  rw [isGloballyAhlforsRegularMeasure_iff,
    support_treeLimitMeasure_eq hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd]
  exact ⟨_, _, hreg.mono_scale hediam_pos hediam_le⟩

/-- The Hausdorff dimension of `treeLimitSetℂ r a Q` equals `s`. -/
theorem dimH_treeLimitSetℂ : dimH (treeLimitSetℂ r a Q) = ENNReal.ofReal s := by
  have := isProbabilityMeasure_treeLimitMeasure hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd
  exact (isAhlforsRegularUpTo_treeLimitMeasure hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi
    hQ_bdd hsmall hQ_bilip).dimH_eq (treeLimitSetℂ_nonempty r a Q (by omega)) (measure_ne_top _ _)

/-! ### Section 3: Discrete-to-Continuous Logarithmic Potential Limit -/

private lemma tree_outer_shell_sum_le {ω : ℕ → Fin N} {k n : ℕ} {δ₀ M : ℝ}
    (hδ₀_pos : 0 < δ₀) (hδ₀_eq : δ₀ = ((chebGapConst / 4) * (N : ℝ) ^ (-2 : ℤ) / 2) * r ^ k)
    (hM : 8 * C₁ * (N : ℝ) ≤ M) (hrn : 4 * C₁ * (N : ℝ) * r ^ n ≤ δ₀ / 2)
    {φ : ℂ → ℝ} (hφ_eq : ∀ {y : ℂ}, δ₀ ≤ ‖treeLimitMapℂ r a Q ω - y‖ →
      ‖treeLimitMapℂ r a Q ω - y‖ ≤ M → φ y = Real.log ‖treeLimitMapℂ r a Q ω - y‖) :
    ((N : ℝ) ^ n)⁻¹ * ∑ ℓ ∈ (Finset.Icc 1 n).filter (fun ℓ ↦ n - ℓ < k),
      ∑ u ∈ ncaShell (seqPrefix n ω) ℓ, |φ (treePtℂ r a Q n u) -
          Real.log (|treePt r a Q n (seqPrefix n ω) - treePt r a Q n u|)| ≤
      4 * C₁ * (N : ℝ) * r ^ n / δ₀ := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega); have hcpos := chebGapConst_pos
  have hr1 : r < 1 := by linarith [(r_le_inv_and_half hN hs0 hs1 hr0 hr).2]
  set w_n := seqPrefix n ω; set z₀ := treeLimitMapℂ r a Q ω; set x_n := treePtℂ r a Q n w_n
  set I_out := (Finset.Icc 1 n).filter (fun ℓ ↦ n - ℓ < k)
  have hz₀_le : ‖z₀‖ ≤ 4 * C₁ * (N : ℝ) := by
    simpa [z₀, treeLimitMapℂ_apply, Complex.norm_real] using
      abs_treeLimitMap_le hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd ω
  have hx_dist : ‖z₀ - x_n‖ ≤ 4 * C₁ * (N : ℝ) * r ^ n := by
    simpa [z₀, x_n, treeLimitMapℂ_apply, treePtℂ_apply, ← Complex.ofReal_sub, Complex.norm_real]
      using abs_treeLimitMap_sub_treePt_le hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd n ω
  have hterm : ∀ ℓ ∈ I_out, ∀ u ∈ ncaShell w_n ℓ,
      |φ (treePtℂ r a Q n u) - Real.log (|treePt r a Q n w_n - treePt r a Q n u|)| ≤
        4 * C₁ * (N : ℝ) * r ^ n / δ₀ := fun ℓ hℓ u hu ↦ by
    obtain ⟨⟨hℓ1, hℓn⟩, hlt_k⟩ : (1 ≤ ℓ ∧ ℓ ≤ n) ∧ n - ℓ < k := by
      simpa [I_out, Finset.mem_filter, Finset.mem_Icc] using hℓ
    have hsep := (treePt_sep_nca hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd hsmall hQ_bilip
      hℓ1 hℓn hu).1
    have hpow : r ^ k ≤ r ^ (n - ℓ) := pow_le_pow_of_le_one hr0.le hr1.le (by omega)
    have hdu_ge : 2 * δ₀ ≤ |treePt r a Q n w_n - treePt r a Q n u| :=
      (by rw [hδ₀_eq]; ring : 2 * δ₀ = (chebGapConst / 4) * (N : ℝ) ^ (-2 : ℤ) * r ^ k).trans_le
        ((by gcongr : _ ≤ (chebGapConst / 4) * (N : ℝ) ^ (-2 : ℤ) * r ^ (n - ℓ)).trans hsep)
    have hdu_eq : |treePt r a Q n w_n - treePt r a Q n u| = ‖x_n - treePtℂ r a Q n u‖ := by
      simp [x_n, treePtℂ_apply, ← Complex.ofReal_sub, Complex.norm_real]
    have hd_diff : |‖z₀ - treePtℂ r a Q n u‖ - ‖x_n - treePtℂ r a Q n u‖| ≤ ‖z₀ - x_n‖ := by
      simpa [sub_sub_sub_cancel_right] using
        abs_norm_sub_norm_le (z₀ - treePtℂ r a Q n u) (x_n - treePtℂ r a Q n u)
    have hd0_ge : δ₀ ≤ ‖z₀ - treePtℂ r a Q n u‖ := by linarith [(abs_le.mp hd_diff).1]
    have hd0_le : ‖z₀ - treePtℂ r a Q n u‖ ≤ M := (norm_sub_le z₀ _).trans (by
      have : ‖treePtℂ r a Q n u‖ ≤ 4 * C₁ * (N : ℝ) := by
        simpa [treePtℂ_apply, Complex.norm_real] using
          abs_treePt_le hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd n u
      linarith)
    rw [hφ_eq hd0_ge hd0_le, hdu_eq]
    exact (abs_log_sub_log_le hδ₀_pos hd0_ge (by linarith)).trans
      (div_le_div_of_nonneg_right (hd_diff.trans hx_dist) hδ₀_pos.le)
  have hsum_le : ∑ ℓ ∈ I_out, ∑ u ∈ ncaShell w_n ℓ,
        |φ (treePtℂ r a Q n u) - Real.log (|treePt r a Q n w_n - treePt r a Q n u|)| ≤
      ((I_out.biUnion (ncaShell w_n)).card : ℝ) * (4 * C₁ * (N : ℝ) * r ^ n / δ₀) := by
    rw [Finset.card_biUnion fun ℓ₁ _ ℓ₂ _ hne ↦ pairwise_disjoint_ncaShell w_n hne,
      Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun ℓ hℓ ↦
      (Finset.sum_le_sum fun u hu ↦ hterm ℓ hℓ u hu).trans_eq (by simp)
  have hcard : ((I_out.biUnion (ncaShell w_n)).card : ℝ) ≤ (N : ℝ) ^ n := by
    exact_mod_cast (by simpa [Fintype.card_fun, Fintype.card_fin] using
      Finset.card_le_univ (I_out.biUnion (ncaShell w_n)) :
        (I_out.biUnion (ncaShell w_n)).card ≤ N ^ n)
  exact ((mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans
    (by gcongr : _ ≤ ((N : ℝ) ^ n)⁻¹ * ((N : ℝ) ^ n * (4 * C₁ * (N : ℝ) * r ^ n / δ₀)))).trans_eq
    (by field_simp [hNpos.ne'])

private lemma tree_inner_shell_sum_le {ω : ℕ → Fin N} {k n : ℕ} {L_bd : ℝ} (hLbd : 0 ≤ L_bd)
    {φ : ℂ → ℝ} (hφ_bd : ∀ y : ℂ, |φ y| ≤ L_bd) :
    ((N : ℝ) ^ n)⁻¹ * ∑ ℓ ∈ (Finset.Icc 1 n).filter (fun ℓ ↦ ¬ n - ℓ < k),
      ∑ u ∈ ncaShell (seqPrefix n ω) ℓ, |φ (treePtℂ r a Q n u) -
          Real.log (|treePt r a Q n (seqPrefix n ω) - treePt r a Q n u|)| ≤
      ((N : ℝ)⁻¹) ^ k * ((L_bd + max |Real.log ((chebGapConst / 4) * (N : ℝ) ^ (-2 : ℤ))|
            |Real.log (10 * C₁ * (N : ℝ))| + (k : ℝ) * |Real.log r|) *
          (∑' t : ℕ, ((N : ℝ)⁻¹) ^ t) +
          |Real.log r| * (∑' t : ℕ, (t : ℝ) * ((N : ℝ)⁻¹) ^ t)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega); have hcpos := chebGapConst_pos
  have ⟨hNinv_pos, hNinv_lt1⟩ : (0 : ℝ) < (N : ℝ)⁻¹ ∧ (N : ℝ)⁻¹ < 1 :=
    ⟨inv_pos.mpr hNpos, inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1 < N by omega))⟩
  set w_n := seqPrefix n ω; set A_lo : ℝ := (chebGapConst / 4) * (N : ℝ) ^ (-2 : ℤ)
  set A_hi : ℝ := 10 * C₁ * (N : ℝ); set B : ℝ := max |Real.log A_lo| |Real.log A_hi|
  have ⟨hAlo_pos, hAhi_pos, hB_nn⟩ : 0 < A_lo ∧ 0 < A_hi ∧ 0 ≤ B :=
    ⟨by positivity, by positivity, le_max_of_le_left (abs_nonneg _)⟩
  have hsum0 : Summable (fun t : ℕ ↦ ((N : ℝ)⁻¹) ^ t) :=
    summable_geometric_of_lt_one hNinv_pos.le hNinv_lt1
  have hsum1 : Summable (fun t : ℕ ↦ (t : ℝ) * ((N : ℝ)⁻¹) ^ t) := by
    simpa [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖(N : ℝ)⁻¹‖ < 1 by rwa [Real.norm_eq_abs, abs_of_pos hNinv_pos])
  let g : ℕ → ℝ := fun t ↦ ((N : ℝ)⁻¹) ^ k *
    ((L_bd + B + (k : ℝ) * |Real.log r|) * ((N : ℝ)⁻¹) ^ t +
      |Real.log r| * ((t : ℝ) * ((N : ℝ)⁻¹) ^ t))
  set I_in := (Finset.Icc 1 n).filter (fun ℓ ↦ ¬ n - ℓ < k); let ι : ℕ → ℕ := fun ℓ ↦ n - ℓ - k
  have hι_inj : Set.InjOn ι (I_in : Set ℕ) := fun ℓ₁ h₁ ℓ₂ h₂ heq ↦ by
    have := Finset.mem_Icc.mp (Finset.mem_filter.mp h₁).1
    have := Finset.mem_Icc.mp (Finset.mem_filter.mp h₂).1
    have := (Finset.mem_filter.mp h₁).2; have := (Finset.mem_filter.mp h₂).2
    dsimp only [ι] at heq; omega
  have hterm : ∀ ℓ ∈ I_in, ((N : ℝ) ^ n)⁻¹ * ∑ u ∈ ncaShell w_n ℓ,
        |φ (treePtℂ r a Q n u) - Real.log (|treePt r a Q n w_n - treePt r a Q n u|)| ≤
      g (ι ℓ) := fun ℓ hℓ ↦ by
    obtain ⟨⟨hℓ1, hℓn⟩, hge_k⟩ : (1 ≤ ℓ ∧ ℓ ≤ n) ∧ k ≤ n - ℓ := by
      simpa [I_in, Finset.mem_filter, Finset.mem_Icc] using hℓ
    have hlog_u : ∀ u ∈ ncaShell w_n ℓ, |Real.log (|treePt r a Q n w_n - treePt r a Q n u|)| ≤
        B + ((n - ℓ : ℕ) : ℝ) * |Real.log r| := fun u hu ↦ by
      obtain ⟨hlo, hhi⟩ := treePt_sep_nca hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd
        hsmall hQ_bilip hℓ1 hℓn hu
      have hll : Real.log A_lo + ((n - ℓ : ℕ) : ℝ) * Real.log r ≤
          Real.log (|treePt r a Q n w_n - treePt r a Q n u|) := by
        rw [← Real.log_pow, ← Real.log_mul hAlo_pos.ne' (pow_pos hr0 _).ne']
        exact Real.log_le_log (by positivity) hlo
      have hlu : Real.log (|treePt r a Q n w_n - treePt r a Q n u|) ≤
          Real.log A_hi + ((n - ℓ : ℕ) : ℝ) * Real.log r := by
        rw [← Real.log_pow, ← Real.log_mul hAhi_pos.ne' (pow_pos hr0 _).ne']
        exact Real.log_le_log ((by positivity : 0 < A_lo * r ^ (n - ℓ)).trans_le hlo) hhi
      have hnn : (0 : ℝ) ≤ (n - ℓ : ℕ) := Nat.cast_nonneg _
      exact abs_le.mpr ⟨by
        linarith [(neg_le_neg (le_max_left |Real.log A_lo| |Real.log A_hi|)).trans (neg_abs_le _),
          mul_le_mul_of_nonneg_left (neg_abs_le (Real.log r)) hnn],
        by linarith [(le_abs_self (Real.log A_hi)).trans (le_max_right |Real.log A_lo| _),
          mul_le_mul_of_nonneg_left (le_abs_self (Real.log r)) hnn]⟩
    have hmass : ((N : ℝ) ^ n)⁻¹ * ((ncaShell w_n ℓ).card : ℝ) ≤ ((N : ℝ)⁻¹) ^ (n - ℓ) := by
      have hcR : ((ncaShell w_n ℓ).card : ℝ) ≤ (N : ℝ) ^ ℓ := by
        exact_mod_cast (by rw [card_ncaShell hℓ1 hℓn]
                           exact (Nat.mul_le_mul_right _ (Nat.sub_le N 1)).trans_eq
                             (by rw [← pow_succ', Nat.sub_add_cancel hℓ1]) :
          (ncaShell w_n ℓ).card ≤ N ^ ℓ)
      exact (mul_le_mul_of_nonneg_left hcR (by positivity)).trans_eq (by
        rw [show (N : ℝ) ^ n = (N : ℝ) ^ ℓ * (N : ℝ) ^ (n - ℓ) by
          rw [← pow_add, Nat.add_sub_of_le hℓn], inv_pow]; field_simp [hNpos.ne'])
    calc ((N : ℝ) ^ n)⁻¹ * ∑ u ∈ ncaShell w_n ℓ,
            |φ (treePtℂ r a Q n u) - Real.log (|treePt r a Q n w_n - treePt r a Q n u|)|
        ≤ (((N : ℝ) ^ n)⁻¹ * ((ncaShell w_n ℓ).card : ℝ)) *
            (L_bd + B + ((n - ℓ : ℕ) : ℝ) * |Real.log r|) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun u hu ↦
            (abs_sub _ _).trans (add_le_add (hφ_bd _) (hlog_u u hu))).trans_eq (by simp; ring))
            (by positivity)
      _ ≤ ((N : ℝ)⁻¹) ^ (n - ℓ) * (L_bd + B + ((n - ℓ : ℕ) : ℝ) * |Real.log r|) := by gcongr
      _ = g (ι ℓ) := by
          rw [show n - ℓ = k + ι ℓ by dsimp only [ι]; omega, pow_add, Nat.cast_add]
          dsimp only [g]; ring
  rw [Finset.mul_sum]
  calc ∑ ℓ ∈ I_in, ((N : ℝ) ^ n)⁻¹ * ∑ u ∈ ncaShell w_n ℓ,
          |φ (treePtℂ r a Q n u) - Real.log (|treePt r a Q n w_n - treePt r a Q n u|)|
      ≤ ∑ t ∈ I_in.image ι, g t := (Finset.sum_le_sum hterm).trans_eq
          (Finset.sum_image (fun a ha b hb h ↦ hι_inj ha hb h)).symm
    _ ≤ ∑' t, g t :=
        (((hsum0.mul_left _).add (hsum1.mul_left _)).mul_left _).sum_le_tsum (I_in.image ι)
          (fun t _ ↦ by dsimp only [g]; positivity)
    _ = ((N : ℝ)⁻¹) ^ k * ((L_bd + B + (k : ℝ) * |Real.log r|) * (∑' t : ℕ, ((N : ℝ)⁻¹) ^ t) +
          |Real.log r| * (∑' t : ℕ, (t : ℝ) * ((N : ℝ)⁻¹) ^ t)) := by
        dsimp only [g]
        rw [tsum_mul_left, Summable.tsum_add (hsum0.mul_left _) (hsum1.mul_left _),
          tsum_mul_left, tsum_mul_left]

/-- If the discrete potentials `treeDiscretePotential r a Q n (seqPrefix n ω)` converge to `L`,
then `planarLogPotential (treeLimitMeasure r a Q) (treeLimitMapℂ r a Q ω) = L`. -/
theorem planarLogPotential_treeLimitMapℂ_eq_of_tendsto {ω : ℕ → Fin N} {L : ℝ}
    (hL : Tendsto (fun n ↦ treeDiscretePotential r a Q n (seqPrefix n ω)) atTop (𝓝 L)) :
    planarLogPotential (treeLimitMeasure r a Q) (treeLimitMapℂ r a Q ω) = L := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega); have hcpos := chebGapConst_pos
  have ⟨hNinv_pos, hNinv_lt1⟩ : (0 : ℝ) < (N : ℝ)⁻¹ ∧ (N : ℝ)⁻¹ < 1 :=
    ⟨inv_pos.mpr hNpos, inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1 < N by omega))⟩
  have hr1 : r < 1 := by linarith [(r_le_inv_and_half hN hs0 hs1 hr0 hr).2]
  have := isProbabilityMeasure_treeLimitMeasure hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd
  have hμ_compl := treeLimitMeasure_compl_eq_zero hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd
  have hreg := isAhlforsRegularUpTo_treeLimitMeasure hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi
    hQ_bdd hsmall hQ_bilip
  set μ := treeLimitMeasure r a Q; set z₀ := treeLimitMapℂ r a Q ω
  set A_lo : ℝ := (chebGapConst / 4) * (N : ℝ) ^ (-2 : ℤ)
  set R : ℝ := 4 * C₁ * (N : ℝ); set M : ℝ := max (2 * R) 1
  set B : ℝ := max |Real.log A_lo| |Real.log (10 * C₁ * (N : ℝ))|
  set C_ball : ℝ := A_lo ^ (-s) * 2 ^ s; set r₀ : ℝ := 10 * C₁ * (N : ℝ)
  have ⟨hAlo_pos, hCball_pos, hr₀_pos⟩ : 0 < A_lo ∧ 0 < C_ball ∧ 0 < r₀ :=
    ⟨by positivity, by positivity, by positivity⟩
  have hμ_ballR : μ (Metric.closedBall (0 : ℂ) R)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr (by
      rintro _ ⟨η, rfl⟩
      simpa [mem_closedBall_zero_iff, treeLimitMapℂ_apply, Complex.norm_real] using
        abs_treeLimitMap_le hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd η)) hμ_compl
  have hball : ∀ z : ℂ, ∀ ρ : ℝ, 0 < ρ → ρ < r₀ →
      μ (Metric.closedBall z ρ) ≤ ENNReal.ofReal (C_ball * ρ ^ s) := fun z ρ hρ hρ0 ↦
    ball_upper_of_isAhlforsRegularUpTo hμ_compl hreg z hρ
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 20 * C₁ * (N : ℝ))).mpr (by linarith))
  have hint_log := integrable_log_norm_sub_of_ball_upper hμ_ballR hCball_pos hs0 hr₀_pos hball z₀
  have hz₀_le : ‖z₀‖ ≤ R := by
    simpa [z₀, treeLimitMapℂ_apply, Complex.norm_real] using
      abs_treeLimitMap_le hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd ω
  have hrpow_s : r ^ s = (N : ℝ)⁻¹ := eq_inv_of_mul_eq_one_right hr
  have htend_pow : Tendsto (fun k : ℕ ↦ ((N : ℝ)⁻¹) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hNinv_pos.le hNinv_lt1
  have htend_kpow : Tendsto (fun k : ℕ ↦ (k : ℝ) * ((N : ℝ)⁻¹) ^ k) atTop (𝓝 0) :=
    (show Summable (fun k : ℕ ↦ (k : ℝ) * ((N : ℝ)⁻¹) ^ k) by
      simpa [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1
        (show ‖(N : ℝ)⁻¹‖ < 1 by rwa [Real.norm_eq_abs, abs_of_pos hNinv_pos])).tendsto_atTop_zero
  set S₀ : ℝ := ∑' t : ℕ, ((N : ℝ)⁻¹) ^ t; set S₁ : ℝ := ∑' t : ℕ, (t : ℝ) * ((N : ℝ)⁻¹) ^ t
  refine eq_of_forall_dist_le fun ε hε ↦ le_of_lt ?_; rw [Real.dist_eq]
  obtain ⟨δ₁, hδ₁_pos, hδ₁_int⟩ := exists_integral_closedBall_abs_log_lt_of_ball_upper
    hCball_pos hs0 hr₀_pos hball (show 0 < ε / 8 by positivity)
  let δ : ℕ → ℝ := fun k ↦ (A_lo / 2) * r ^ k
  let L_bd : ℕ → ℝ := fun k ↦ |Real.log (A_lo / 2)| + (k : ℝ) * |Real.log r| + |Real.log M|
  let tailBd : ℕ → ℝ := fun k ↦
    ((N : ℝ)⁻¹) ^ k * ((L_bd k + B + (k : ℝ) * |Real.log r|) * S₀ + |Real.log r| * S₁)
  have htend_δ : Tendsto δ atTop (𝓝 0) := by
    simpa [δ] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).const_mul (A_lo / 2)
  have htend_b : Tendsto (fun k ↦ C_ball * (δ k) ^ s * L_bd k) atTop (𝓝 0) := by
    rw [show (fun k : ℕ ↦ C_ball * (δ k) ^ s * L_bd k) = fun k : ℕ ↦
        C_ball * (A_lo / 2) ^ s * ((|Real.log (A_lo / 2)| + |Real.log M|) * ((N : ℝ)⁻¹) ^ k +
          |Real.log r| * ((k : ℝ) * ((N : ℝ)⁻¹) ^ k)) from funext fun k ↦ by
      rw [show (δ k) ^ s = (A_lo / 2) ^ s * ((N : ℝ)⁻¹) ^ k by
        rw [Real.mul_rpow (by positivity) (pow_nonneg hr0.le k), ← Real.rpow_natCast r k,
          ← Real.rpow_mul hr0.le, mul_comm (k : ℝ) s, Real.rpow_mul hr0.le, hrpow_s,
          Real.rpow_natCast]]
      simp only [L_bd]; ring]
    simpa using ((htend_pow.const_mul _).add (htend_kpow.const_mul _)).const_mul _
  have htend_t : Tendsto tailBd atTop (𝓝 0) := by
    rw [show tailBd = fun k : ℕ ↦
        ((|Real.log (A_lo / 2)| + |Real.log M| + B) * S₀ + |Real.log r| * S₁) * ((N : ℝ)⁻¹) ^ k +
          (2 * |Real.log r| * S₀) * ((k : ℝ) * ((N : ℝ)⁻¹) ^ k) from
      funext fun k ↦ by simp only [tailBd, L_bd]; ring]
    simpa using (htend_pow.const_mul _).add (htend_kpow.const_mul _)
  obtain ⟨k, ⟨hδ_lt, hb_lt⟩, ht_lt⟩ :=
    ((((tendsto_order.mp htend_δ).2 (min δ₁ (min r₀ 1))
      (lt_min hδ₁_pos (lt_min hr₀_pos zero_lt_one))).and
      ((tendsto_order.mp htend_b).2 (ε / 8) (by positivity))).and
      ((tendsto_order.mp htend_t).2 (ε / 8) (by positivity))).exists
  set δ₀ : ℝ := δ k; have hδ₀_pos : 0 < δ₀ := by positivity
  have ⟨hδ₀_lt_δ₁, hδ₀_lt_r₀, hδ₀_le_M⟩ : δ₀ < δ₁ ∧ δ₀ < r₀ ∧ δ₀ ≤ M :=
    ⟨hδ_lt.trans_le (min_le_left _ _),
     hδ_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _)),
     (hδ_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le.trans (le_max_right _ _)⟩
  have hlog_δ₀_le : |Real.log δ₀| ≤ |Real.log (A_lo / 2)| + (k : ℝ) * |Real.log r| := by
    rw [show Real.log δ₀ = Real.log (A_lo / 2) + (k : ℝ) * Real.log r by
      dsimp only [δ₀, δ]
      rw [Real.log_mul (half_pos hAlo_pos).ne' (pow_pos hr0 k).ne', Real.log_pow]]
    exact (abs_add_le _ _).trans (by rw [abs_mul, Nat.abs_cast])
  let φ_fun : ℂ → ℝ := fun y ↦ Real.log (min (max ‖z₀ - y‖ δ₀) M)
  have hφ_in : ∀ y : ℂ, δ₀ ≤ min (max ‖z₀ - y‖ δ₀) M ∧ min (max ‖z₀ - y‖ δ₀) M ≤ M := fun y ↦
    ⟨le_min (le_max_right _ _) hδ₀_le_M, min_le_right _ _⟩
  have hφ_cont : Continuous φ_fun := Continuous.log
    (((continuous_const.sub continuous_id).norm.max continuous_const).min continuous_const)
    fun y ↦ (hδ₀_pos.trans_le (hφ_in y).1).ne'
  have hφ_bd : ∀ y : ℂ, ‖φ_fun y‖ ≤ L_bd k := fun y ↦ by
    rw [Real.norm_eq_abs, abs_le]; dsimp only [L_bd]
    have := Real.log_le_log hδ₀_pos (hφ_in y).1
    have := Real.log_le_log (hδ₀_pos.trans_le (hφ_in y).1) (hφ_in y).2
    exact ⟨by linarith [neg_abs_le (Real.log δ₀), abs_nonneg (Real.log M)],
      by linarith [le_abs_self (Real.log M), abs_nonneg (Real.log (A_lo / 2)),
        mul_nonneg (Nat.cast_nonneg k) (abs_nonneg (Real.log r))]⟩
  let φ := BoundedContinuousFunction.ofNormedAddCommGroup φ_fun hφ_cont (L_bd k) hφ_bd
  have hφ_eq : ∀ {y : ℂ}, δ₀ ≤ ‖z₀ - y‖ → ‖z₀ - y‖ ≤ M → φ y = Real.log ‖z₀ - y‖ :=
    fun {y} hlo hhi ↦ by simp [φ, φ_fun, max_eq_left hlo, min_eq_left hhi]
  have hterm1 : |planarLogPotential μ z₀ - ∫ y, φ y ∂μ| < ε / 4 := by
    have hint_φ : Integrable (fun y ↦ φ y) μ := Integrable.of_bound
      hφ_cont.aestronglyMeasurable (L_bd k) (Filter.Eventually.of_forall hφ_bd)
    rw [planarLogPotential_def, ← integral_sub hint_log hint_φ]
    set S : Set ℂ := Metric.closedBall z₀ δ₀
    have hae_ind : (fun y ↦ Real.log ‖z₀ - y‖ - φ y) =ᵐ[μ]
        S.indicator (fun y ↦ Real.log ‖z₀ - y‖ - φ y) := by
      filter_upwards [mem_ae_iff.mpr hμ_ballR] with y hy
      by_cases hyS : y ∈ S
      · simp [hyS]
      · simp only [Set.indicator_of_notMem hyS]
        have hgt : δ₀ < ‖z₀ - y‖ := by
          simpa [S, Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hyS
        rw [hφ_eq hgt.le ((norm_sub_le z₀ y).trans (by
          rw [mem_closedBall_zero_iff] at hy; linarith [le_max_left (2 * R) 1])), sub_self]
    rw [integral_congr_ae hae_ind, integral_indicator measurableSet_closedBall]
    have hμS : (μ S).toReal ≤ C_ball * δ₀ ^ s :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hball z₀ δ₀ hδ₀_pos hδ₀_lt_r₀)).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    calc |∫ y in S, (Real.log ‖z₀ - y‖ - φ y) ∂μ|
        ≤ ∫ y in S, ‖Real.log ‖z₀ - y‖ - φ y‖ ∂μ := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (f := fun y ↦ Real.log ‖z₀ - y‖ - φ y) (μ := μ.restrict S)
      _ ≤ ∫ y in S, (|Real.log ‖z₀ - y‖| + L_bd k) ∂μ :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            (hint_log.abs.integrableOn.add (integrableOn_const (measure_ne_top μ S)))
            (Filter.Eventually.of_forall fun y ↦ by
              simpa [Real.norm_eq_abs] using (abs_sub _ _).trans (add_le_add le_rfl
                (by simpa [φ, Real.norm_eq_abs] using hφ_bd y)))
      _ = (∫ y in S, |Real.log ‖z₀ - y‖| ∂μ) + (μ S).toReal * L_bd k := by
          rw [integral_add hint_log.abs.integrableOn (integrableOn_const (measure_ne_top μ S)),
            setIntegral_const, smul_eq_mul, Measure.real_def]
      _ ≤ (∫ y in Metric.closedBall z₀ δ₁, |Real.log ‖z₀ - y‖| ∂μ) + C_ball * δ₀ ^ s * L_bd k :=
          add_le_add (setIntegral_mono_set hint_log.abs.integrableOn
            (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
            (Filter.Eventually.of_forall (Metric.closedBall_subset_closedBall hδ₀_lt_δ₁.le)))
            (by gcongr)
      _ < ε / 4 := by linarith [hδ₁_int z₀]
  have hev_t2 : ∀ᶠ n in atTop, |∫ y, φ y ∂(treeLevelMeasure r a Q n) - ∫ y, φ y ∂μ| < ε / 4 := by
    simpa [Real.dist_eq] using Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp
      (tendsto_integral_treeLevelMeasure hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd φ)
      (ε / 4) (by positivity))
  have hev_t4 : ∀ᶠ n in atTop, |treeDiscretePotential r a Q n (seqPrefix n ω) - L| < ε / 4 := by
    simpa [Real.dist_eq] using Filter.eventually_atTop.mpr
      (Metric.tendsto_atTop.mp hL (ε / 4) (by positivity))
  obtain ⟨n, ⟨⟨hn_t2, hn_t4⟩, hn_rn⟩, hn_out⟩ := (((hev_t2.and hev_t4).and
      (((tendsto_order.mp (by simpa using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).const_mul R)).2 (δ₀ / 2)
        (half_pos hδ₀_pos)).mono fun _ h ↦ h.le)).and
      ((tendsto_order.mp (by
        simpa [inv_pow] using (htend_pow.mul_const (L_bd k)).add
          (((tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).const_mul R).div_const δ₀) :
        Tendsto (fun n : ℕ ↦ ((N : ℝ) ^ n)⁻¹ * L_bd k + R * r ^ n / δ₀) atTop (𝓝 0))).2
        (ε / 8) (by positivity))).exists
  have hterm3 : |∫ y, φ y ∂(treeLevelMeasure r a Q n) -
      treeDiscretePotential r a Q n (seqPrefix n ω)| < ε / 4 := by
    set w_n := seqPrefix n ω
    let E : (Fin n → Fin N) → ℝ := fun u ↦
      φ (treePtℂ r a Q n u) - Real.log (|treePt r a Q n w_n - treePt r a Q n u|)
    rw [show ∫ y, φ y ∂(treeLevelMeasure r a Q n) - treeDiscretePotential r a Q n w_n =
        ((N : ℝ) ^ n)⁻¹ * φ (treePtℂ r a Q n w_n) +
          ((N : ℝ) ^ n)⁻¹ * ∑ ℓ ∈ Finset.Icc 1 n, ∑ u ∈ ncaShell w_n ℓ, E u by
      rw [integral_treeLevelMeasure, treeDiscretePotential_def, ← Finset.add_sum_erase _ _
        (Finset.mem_univ w_n), mul_add, add_sub_assoc, ← mul_sub, ← Finset.sum_sub_distrib,
        erase_univ_eq_biUnion_ncaShell, Finset.sum_biUnion fun ℓ₁ _ ℓ₂ _ hne ↦
          pairwise_disjoint_ncaShell w_n hne]]
    have hout := tree_outer_shell_sum_le hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd hsmall
      hQ_bilip (ω := ω) (k := k) (n := n) (φ := fun y ↦ φ y) hδ₀_pos rfl
      (by linarith [le_max_left (2 * R) 1]) hn_rn (fun h1 h2 ↦ hφ_eq h1 h2)
    have hin := tree_inner_shell_sum_le hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd hsmall
      hQ_bilip (ω := ω) (k := k) (n := n) (φ := fun y ↦ φ y)
      (show 0 ≤ L_bd k by dsimp only [L_bd]; positivity)
      (fun y ↦ by simpa [φ, Real.norm_eq_abs] using hφ_bd y)
    have hsum_bd : ((N : ℝ) ^ n)⁻¹ * ∑ ℓ ∈ Finset.Icc 1 n, ∑ u ∈ ncaShell w_n ℓ, |E u| ≤
        4 * C₁ * (N : ℝ) * r ^ n / δ₀ + tailBd k := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) (fun ℓ ↦ n - ℓ < k), mul_add]
      exact add_le_add hout hin
    have htri0 : |((N : ℝ) ^ n)⁻¹ * φ (treePtℂ r a Q n w_n) +
          ((N : ℝ) ^ n)⁻¹ * ∑ ℓ ∈ Finset.Icc 1 n, ∑ u ∈ ncaShell w_n ℓ, E u| ≤
        ((N : ℝ) ^ n)⁻¹ * L_bd k +
          ((N : ℝ) ^ n)⁻¹ * ∑ ℓ ∈ Finset.Icc 1 n, ∑ u ∈ ncaShell w_n ℓ, |E u| :=
      (abs_add_le _ _).trans (add_le_add
        (by rw [abs_mul, abs_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left (by simpa [φ, Real.norm_eq_abs] using hφ_bd _)
              (by positivity))
        (by rw [abs_mul, abs_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)) (by positivity)))
    linarith
  have htri2 := abs_sub_le (∫ y, φ y ∂μ) (∫ y, φ y ∂(treeLevelMeasure r a Q n)) L
  rw [abs_sub_comm (∫ y, φ y ∂μ) (∫ y, φ y ∂(treeLevelMeasure r a Q n))] at htri2
  linarith [abs_sub_le (planarLogPotential μ z₀) (∫ y, φ y ∂μ) L,
    abs_sub_le (∫ y, φ y ∂(treeLevelMeasure r a Q n))
      (treeDiscretePotential r a Q n (seqPrefix n ω)) L]

/-- Discrete-to-continuous logarithmic potential limit: if `treeDiscretePotential r a Q n w` is
uniformly approximated by `c n` up to `err n → 0` with `c n → c_inf`, then
`planarLogPotential (treeLimitMeasure r a Q)` equals `c_inf` on `treeLimitSetℂ r a Q`. -/
theorem planarLogPotential_eqOn_const_of_discrete_approx {c err : ℕ → ℝ} {c_inf : ℝ}
    (hc : Tendsto c atTop (𝓝 c_inf)) (herr : Tendsto err atTop (𝓝 0))
    (happrox : ∀ n ≥ 1, ∀ w : Fin n → Fin N,
      |treeDiscretePotential r a Q n w - c n| ≤ err n) :
    ∀ z ∈ treeLimitSetℂ r a Q, planarLogPotential (treeLimitMeasure r a Q) z = c_inf := by
  rintro _ ⟨ω, rfl⟩
  refine planarLogPotential_treeLimitMapℂ_eq_of_tendsto hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi
    hQ_bdd hsmall hQ_bilip ?_
  have hzero :
      Tendsto (fun n ↦ treeDiscretePotential r a Q n (seqPrefix n ω) - c n) atTop (𝓝 0) :=
    squeeze_zero_norm' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ by
      simpa [Real.norm_eq_abs] using happrox n hn (seqPrefix n ω)⟩) herr
  simpa using hzero.add hc

/-- Specialization of `planarLogPotential_eqOn_const_of_discrete_approx` to the Chebyshev profile
error bound `|g_n(w) - c_n - N^{-n} β_{w_{n-1}}| ≤ N^{-n} η`. -/
theorem planarLogPotential_eqOn_const_of_chebProfile_approx {c : ℕ → ℝ} {c_inf η : ℝ}
    (hc : Tendsto c atTop (𝓝 c_inf))
    (happrox : ∀ (k : ℕ) (w : Fin (k + 1) → Fin N),
      |treeDiscretePotential r a Q (k + 1) w - c (k + 1) -
          ((N : ℝ) ^ (k + 1))⁻¹ * chebProfile N (w (Fin.last k))| ≤
        ((N : ℝ) ^ (k + 1))⁻¹ * η) :
    ∀ z ∈ treeLimitSetℂ r a Q, planarLogPotential (treeLimitMeasure r a Q) z = c_inf := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hNinv_lt1 : (N : ℝ)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1 < N by omega))
  let Mβ : ℝ :=
    Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun j : Fin N ↦ |chebProfile N j|)
  refine planarLogPotential_eqOn_const_of_discrete_approx hN hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi
    hQ_bdd hsmall hQ_bilip hc (err := fun n ↦ ((N : ℝ) ^ n)⁻¹ * (|η| + Mβ))
    (by simpa [inv_pow] using (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hNpos.le)
      hNinv_lt1).mul_const (|η| + Mβ)) ?_
  rintro (_ | k) hn w
  · omega
  · have htri := abs_add_le (treeDiscretePotential r a Q (k + 1) w - c (k + 1) -
        ((N : ℝ) ^ (k + 1))⁻¹ * chebProfile N (w (Fin.last k)))
      (((N : ℝ) ^ (k + 1))⁻¹ * chebProfile N (w (Fin.last k)))
    rw [sub_add_cancel, abs_mul, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hNpos.le _))] at htri
    have h2 : |chebProfile N (w (Fin.last k))| ≤ Mβ :=
      Finset.le_sup' (fun j : Fin N ↦ |chebProfile N j|) (Finset.mem_univ _)
    have : ((N : ℝ) ^ (k + 1))⁻¹ * (η + |chebProfile N (w (Fin.last k))|) ≤
        ((N : ℝ) ^ (k + 1))⁻¹ * (|η| + Mβ) := by gcongr; exact le_abs_self η
    linarith [happrox k w]

end SeparatedTree

end BoundedTree

/-- Inductive $N$-adic tree Ahlfors regularity theorem: for large $N$, nearest-common-ancestor
shells satisfy two-sided separation, the discrete generations $K_n$ converge in Hausdorff distance
to a compact $s$-Ahlfors regular set $K \subset \mathbb{R} \subset \mathbb{C}$, and the discrete
uniform measures converge weakly to an $s$-Ahlfors regular probability measure supported on $K$.
-/
theorem lemma_ahlfors_regular {s C₁ : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 2) (hC₁ : 0 < C₁) :
    ∃ c_lo c_hi : ℝ, 0 < c_lo ∧ 0 < c_hi ∧
      ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ {N : ℕ}, N₀ ≤ N → ∀ {r : ℝ}, 0 < r → (N : ℝ) * r ^ s = 1 →
        ∀ {a : ∀ n, (Fin n → Fin N) → ℝ} {Q : ∀ n, (Fin n → Fin N) → ℝ → ℝ},
          (∀ w : Fin 0 → Fin N, a 0 w = 1) →
          (∀ n (w : Fin n → Fin N), 1 ≤ a n w) →
          (∀ k (w : Fin (k + 1) → Fin N),
            a (k + 1) w ≤ C₁ * (N : ℝ) * Real.sin (chebAngle N (w (Fin.last k)))) →
          (∀ n (w : Fin n → Fin N) (j : Fin N), |Q n w (chebNode N j)| ≤ 2) →
          (∀ n (w : Fin n → Fin N) (j k : Fin N),
            |chebNode N j - chebNode N k| / 2 ≤ |Q n w (chebNode N j) - Q n w (chebNode N k)| ∧
              |Q n w (chebNode N j) - Q n w (chebNode N k)| ≤
                2 * |chebNode N j - chebNode N k|) →
          (∀ (n ℓ : ℕ), 1 ≤ ℓ → ℓ ≤ n → ∀ w : Fin n → Fin N,
            ((ncaShell w ℓ).image (treePt r a Q n)).card = (N - 1) * N ^ (ℓ - 1) ∧
              ∀ u ∈ ncaShell w ℓ,
                c_lo * (N : ℝ) ^ (-2 : ℤ) * r ^ (n - ℓ) ≤
                  |treePt r a Q n w - treePt r a Q n u| ∧
                |treePt r a Q n w - treePt r a Q n u| ≤ c_hi * C₁ * (N : ℝ) * r ^ (n - ℓ)) ∧
          IsCompact (treeLimitSetℂ r a Q) ∧ (∀ z ∈ treeLimitSetℂ r a Q, z.im = 0) ∧
          Tendsto (fun n ↦ Metric.hausdorffDist (treeLevelSetℂ r a Q n) (treeLimitSetℂ r a Q))
            atTop (𝓝 0) ∧
          IsAhlforsDavidRegularSet s (treeLimitSetℂ r a Q) ∧
          IsProbabilityMeasure (treeLimitMeasure r a Q) ∧
          Measure.support (treeLimitMeasure r a Q) = treeLimitSetℂ r a Q ∧
          IsGloballyAhlforsRegularMeasure (treeLimitMeasure r a Q) s ∧
          (∀ f : BoundedContinuousFunction ℂ ℝ,
            Tendsto (fun n ↦ ∫ z, f z ∂(treeLevelMeasure r a Q n)) atTop
              (𝓝 (∫ z, f z ∂(treeLimitMeasure r a Q)))) := by
  obtain ⟨N₀, hN₀_ge, hN₀⟩ := exists_tree_large_N hs0 hs1 hC₁
  refine ⟨chebGapConst / 4, 10, by linarith [chebGapConst_pos], by norm_num, N₀, hN₀_ge,
    fun {N} hN {r} hr0 hr {a Q} ha0 ha_lo ha_hi hQ_bdd hQ_bilip ↦ ?_⟩
  have hN2 : 2 ≤ N := hN₀_ge.trans hN; have hsmall := hN₀ hN hr0 hr
  exact ⟨fun n ℓ hℓ1 hℓn w ↦
      ⟨card_image_ncaShell hN2 hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd hsmall hQ_bilip
          hℓ1 hℓn w,
        fun u hu ↦ treePt_sep_nca hN2 hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd hsmall hQ_bilip
          hℓ1 hℓn hu⟩,
    isCompact_treeLimitSetℂ hN2 hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd,
    fun _ hz ↦ im_eq_zero_of_mem_treeLimitSetℂ r a Q hz,
    tendsto_hausdorffDist_treeLevelSetℂ hN2 hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd,
    isAhlforsDavidRegularSet_treeLimitSetℂ hN2 hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd hsmall
      hQ_bilip,
    isProbabilityMeasure_treeLimitMeasure hN2 hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd,
    support_treeLimitMeasure_eq hN2 hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd,
    isGloballyAhlforsRegularMeasure_treeLimitMeasure hN2 hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi
      hQ_bdd hsmall hQ_bilip,
    fun f ↦ tendsto_integral_treeLevelMeasure hN2 hs0 hs1 hC₁ hr0 hr ha0 ha_lo ha_hi hQ_bdd f⟩

end TreeAnalysis

end Papers.arxiv_2610_15805
