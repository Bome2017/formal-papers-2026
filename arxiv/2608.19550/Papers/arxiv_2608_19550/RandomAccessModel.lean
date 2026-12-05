module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geertrui Van de Voorde, Ferdinando Zullo,
   "Weak arcs and applications to the DNA-based storage access problem", arXiv:2608.19550 (v1),
   https://arxiv.org/abs/2608.19550. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Projectivization.Frame
public import PaperLib.LinearAlgebra.Projectivization.Subspace
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.ProductMeasure

import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Random-Access Stopping Time and Subset-Spanning Expectations

This module develops the probabilistic random-access recovery model and subset-spanning expectation
identities for DNA-based storage systems represented as multisets of projective points in
$\mathrm{PG}(n-1, q)$, following Sections 1.1 and 3.1 of Van de Voorde and Zullo
(`arXiv:2608.19550v1`), under standard Lean axioms.

## Main declarations

- **Probabilistic random-access model**:
  - `Papers.arxiv_2608_19550.iidUniformMeasure`: infinite product measure on
    $\mathbb{N} \to \iota$ with uniform marginal `MeasureTheory.Measure.ofMultiset Finset.univ.val`.
  - `Papers.arxiv_2608_19550.recoveryStoppingTime`: first read time $\tau_P(g)(\omega) \in
    \mathbb{N}_\infty$ at which $g(\omega(0)), \dots, g(\omega(m-1))$ span $P$, with measurability,
    positivity ($1 \le \tau_P$), and layer-cake tail-sum identity.
  - `Papers.arxiv_2608_19550.multisetRecoveryExpectation`,
    `Papers.arxiv_2608_19550.worstCaseRecoveryExpectation`: expected recovery read count
    $\mathbb{E}[\tau_P(\mathscr{G})]$ and worst-case expectation $M(\mathscr{G})$, with enumeration
    and linear-equivalence invariance.
- **Spanning and non-spanning subset counts and harmonic/beta expectation formulas**:
  - `Papers.arxiv_2608_19550.alphaCount`, `Papers.arxiv_2608_19550.betaCount`: numbers
    $\alpha_P(\mathscr{G}, s)$ and $\beta_P(\mathscr{G}, s)$ of $s$-submultisets of $\mathscr{G}$
    whose projective span contains (respectively avoids) $P$.
  - `Papers.arxiv_2608_19550.multisetRecoveryExpectation_eq_one_add_sum_beta`,
    `Papers.arxiv_2608_19550.multisetRecoveryExpectation_eq_harmonic_sub`: closed-form subset-sum
    identities for $\mathbb{E}[\tau_P(\mathscr{G})]$.

## Source correspondence

Citing `arxivversion19Aug.tex` (`arXiv:2608.19550v1`):

- Section 1.1: `iidUniformMeasure`, `recoveryStoppingTime`,
  `multisetRecoveryExpectation`, `worstCaseRecoveryExpectation`.
- Section 3.1, Equations (`eq:alpha`)–(`eq:beta`) and Lemma (`lem:alfabeta`):
  `alphaCount`, `betaCount`, `multisetRecoveryExpectation_eq_one_add_sum_beta`,
  `multisetRecoveryExpectation_eq_harmonic_sub`.
-/

public section

namespace Papers.arxiv_2608_19550

/-! ### 1. Probabilistic Random-Access Model -/

/-- The i.i.d. uniform product measure on infinite draw sequences $\mathbb{N} \to \iota$ from a
finite index type $\iota$, with each coordinate distributed according to
`MeasureTheory.Measure.ofMultiset Finset.univ.val`. -/
noncomputable def iidUniformMeasure (ι : Type*) [Fintype ι] [MeasurableSpace ι] :
    MeasureTheory.Measure (ℕ → ι) :=
  MeasureTheory.Measure.infinitePi
    (fun _ : ℕ ↦ MeasureTheory.Measure.ofMultiset (Finset.univ : Finset ι).val)

/-- Explicit unfolding of `iidUniformMeasure`. -/
theorem iidUniformMeasure_def (ι : Type*) [Fintype ι] [MeasurableSpace ι] :
    iidUniformMeasure ι =
      MeasureTheory.Measure.infinitePi
        (fun _ : ℕ ↦ MeasureTheory.Measure.ofMultiset (Finset.univ : Finset ι).val) := by
  rfl

private lemma isProbabilityMeasure_ofMultiset_univ (ι : Type*) [Fintype ι] [Nonempty ι]
    [MeasurableSpace ι] :
    MeasureTheory.IsProbabilityMeasure
      (MeasureTheory.Measure.ofMultiset (Finset.univ : Finset ι).val) := by
  classical
  refine ⟨?_⟩
  rw [MeasureTheory.Measure.ofMultiset, FunLike.coe_sum, Finset.sum_apply,
    show (Finset.univ : Finset ι).val.toFinset = Finset.univ by ext; simp]
  have hterm : ∀ a : ι, (((Finset.univ : Finset ι).val.count a /
      (Finset.univ : Finset ι).val.card : ENNReal) • MeasureTheory.Measure.dirac a) Set.univ =
      (1 : ENNReal) / (Fintype.card ι : ENNReal) := fun a ↦ by
    rw [smul_apply, smul_eq_mul, MeasureTheory.Measure.dirac_apply' _ .univ, Set.indicator_univ,
      Pi.one_apply, mul_one, Multiset.count_univ, Finset.card_val, Finset.card_univ, Nat.cast_one]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact ENNReal.mul_div_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (ENNReal.natCast_ne_top _)

/-- The i.i.d. uniform draw measure on $\mathbb{N} \to \iota$ is a probability measure. -/
scoped instance instIsProbabilityMeasureIidUniformMeasure (ι : Type*) [Fintype ι] [Nonempty ι]
    [MeasurableSpace ι] :
    MeasureTheory.IsProbabilityMeasure (iidUniformMeasure ι) := by
  have _ := isProbabilityMeasure_ofMultiset_univ ι
  rw [iidUniformMeasure_def]; infer_instance

/-- The probability under `iidUniformMeasure ι` that the first $t$ draws equal a prescribed word
$w : \mathrm{Fin}\, t \to \iota$ is $(|\iota|^t)^{-1}$. -/
theorem iidUniformMeasure_word {ι : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] {t : ℕ} (w : Fin t → ι) :
    iidUniformMeasure ι {ω : ℕ → ι | ∀ k : Fin t, ω k = w k} =
      1 / (Fintype.card ι : ENNReal) ^ t := by
  classical
  have _ := isProbabilityMeasure_ofMultiset_univ ι
  have hset : {ω : ℕ → ι | ∀ k : Fin t, ω k = w k} = Set.pi (Finset.range t)
      (fun k : ℕ ↦ if hk : k < t then ({w ⟨k, hk⟩} : Set ι) else .univ) := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
    exact ⟨fun h k hk ↦ by rw [dite_eq_left hk]; exact Set.mem_singleton_iff.mpr (h ⟨k, hk⟩),
      fun h ⟨k, hk⟩ ↦ Set.mem_singleton_iff.mp (by simpa [dite_eq_left hk] using h k hk)⟩
  rw [hset, iidUniformMeasure_def, MeasureTheory.Measure.infinitePi_pi _
    (fun _ _ ↦ DiscreteMeasurableSpace.forall_measurableSet _)]
  have hprod : (∏ k ∈ Finset.range t, MeasureTheory.Measure.ofMultiset (Finset.univ : Finset ι).val
      (if hk : k < t then ({w ⟨k, hk⟩} : Set ι) else .univ)) =
      ∏ _k ∈ Finset.range t, ((1 : ENNReal) / (Fintype.card ι : ENNReal)) :=
    Finset.prod_congr rfl fun k hk ↦ by
      rw [dite_eq_left (Finset.mem_range.mp hk), MeasureTheory.Measure.ofMultiset_apply_singleton,
        Multiset.count_univ, Finset.card_val, Finset.card_univ, Nat.cast_one]
  rw [hprod, Finset.prod_const, Finset.card_range, div_eq_mul_inv, one_mul, ← ENNReal.inv_pow,
    one_div]

/-- Cylinder-event evaluation for `iidUniformMeasure`: for any predicate $Q$ on initial words
$\mathrm{Fin}\, t \to \iota$, the measure of $\{\omega \mid Q(\lambda k.\, \omega(k))\}$ is the
fraction of words satisfying $Q$. -/
theorem iidUniformMeasure_prefixPred {ι : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] {t : ℕ} (Q : (Fin t → ι) → Prop) [DecidablePred Q] :
    iidUniformMeasure ι {ω : ℕ → ι | Q (fun k : Fin t ↦ ω k)} =
      ((Finset.univ.filter Q).card : ENNReal) / (Fintype.card ι : ENNReal) ^ t := by
  classical
  have hpart : {ω : ℕ → ι | Q (fun k : Fin t ↦ ω k)} =
      ⋃ w ∈ Finset.univ.filter Q, {ω : ℕ → ι | ∀ k : Fin t, ω k = w k} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact ⟨fun h ↦ ⟨fun k ↦ ω k, h, fun _ ↦ rfl⟩, fun ⟨w, hw, hω⟩ ↦ funext hω ▸ hw⟩
  have hmeas : ∀ w : Fin t → ι, MeasurableSet {ω : ℕ → ι | ∀ k : Fin t, ω k = w k} := fun w ↦ by
    rw [show {ω : ℕ → ι | ∀ k : Fin t, ω k = w k} =
      ⋂ k : Fin t, (fun ω : ℕ → ι ↦ ω k) ⁻¹' {w k} by ext; simp]
    exact MeasurableSet.iInter fun k ↦
      measurable_pi_apply (k : ℕ) (MeasurableSet.of_discrete (s := ({w k} : Set ι)))
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ.filter Q) : Set (Fin t → ι))
      (fun w : Fin t → ι ↦ {ω : ℕ → ι | ∀ k : Fin t, ω k = w k}) := fun w₁ _ w₂ _ hne ↦
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (funext fun k ↦ (h₁ k).symm.trans (h₂ k))
  rw [hpart, MeasureTheory.measure_biUnion_finset hdisj (fun w _ ↦ hmeas w)]
  simp_rw [iidUniformMeasure_word, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, one_mul]

/-- The random-access recovery stopping time $\tau_P(g)(\omega) \in \mathbb{N}_\infty$, defined as
the smallest number $m \in \mathbb{N}$ of draws such that $P$ lies in the projective span of
$\{g(\omega(0)), \dots, g(\omega(m-1))\}$ (or $\top$ if no finite prefix spans $P$). -/
noncomputable def recoveryStoppingTime {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]
    (g : ι → Projectivization F V) (P : Projectivization F V) (ω : ℕ → ι) : ℕ∞ :=
  sInf {t : ℕ∞ | ∃ m : ℕ, (m : ℕ∞) = t ∧ P ∈ Projectivization.Subspace.span (g '' (ω '' Set.Iio m))}

/-- Explicit unfolding of `recoveryStoppingTime`. -/
theorem recoveryStoppingTime_def {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]
    (g : ι → Projectivization F V) (P : Projectivization F V) (ω : ℕ → ι) :
    recoveryStoppingTime g P ω =
      sInf {t : ℕ∞ | ∃ m : ℕ, (m : ℕ∞) = t ∧
        P ∈ Projectivization.Subspace.span (g '' (ω '' Set.Iio m))} := by
  rfl

/-- `recoveryStoppingTime g P ω ≤ m` if and only if the first $m$ draws span $P$. -/
theorem recoveryStoppingTime_le_natCast_iff {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]
    (g : ι → Projectivization F V) (P : Projectivization F V) (ω : ℕ → ι) (m : ℕ) :
    recoveryStoppingTime g P ω ≤ (m : ℕ∞) ↔
      P ∈ Projectivization.Subspace.span (g '' (ω '' Set.Iio m)) := by
  rw [recoveryStoppingTime_def]
  refine ⟨fun h ↦ ?_, fun h ↦ sInf_le ⟨m, rfl, h⟩⟩
  by_contra hnot
  have hlb : ∀ t ∈ {t : ℕ∞ | ∃ k : ℕ, (k : ℕ∞) = t ∧
      P ∈ Projectivization.Subspace.span (g '' (ω '' Set.Iio k))}, (m + 1 : ℕ∞) ≤ t := by
    rintro _ ⟨k, rfl, hk⟩
    have hkm : ¬ k ≤ m := fun hle ↦ hnot (Projectivization.Subspace.span_le_span
      (Set.image_mono (Set.image_mono (Set.Iio_subset_Iio hle))) hk)
    exact_mod_cast Nat.lt_of_not_ge hkm
  exact ((show (m : ℕ∞) < (m + 1 : ℕ∞) by norm_cast; omega).trans_le (le_sInf hlb)).not_ge h

/-- `(t : ℕ∞) < recoveryStoppingTime g P ω` if and only if the first $t$ draws do not span $P$. -/
theorem natCast_lt_recoveryStoppingTime_iff {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]
    (g : ι → Projectivization F V) (P : Projectivization F V) (ω : ℕ → ι) (t : ℕ) :
    (t : ℕ∞) < recoveryStoppingTime g P ω ↔
      P ∉ Projectivization.Subspace.span (g '' (ω '' Set.Iio t)) := by
  rw [← not_le, recoveryStoppingTime_le_natCast_iff]

/-- Tail event characterization for `recoveryStoppingTime`. -/
theorem setOf_natCast_lt_recoveryStoppingTime {F V ι : Type*} [Field F] [AddCommGroup V]
    [Module F V] (g : ι → Projectivization F V) (P : Projectivization F V) (t : ℕ) :
    {ω : ℕ → ι | (t : ℕ∞) < recoveryStoppingTime g P ω} =
      {ω : ℕ → ι | P ∉ Projectivization.Subspace.span (g '' (ω '' Set.Iio t))} :=
  Set.ext fun ω ↦ natCast_lt_recoveryStoppingTime_iff g P ω t

private lemma not_mem_span_empty {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (P : Projectivization F V) :
    P ∉ Projectivization.Subspace.span (∅ : Set (Projectivization F V)) := by
  rw [Projectivization.Subspace.span_empty]
  intro hmem
  change P ∈ ((⊥ : Projectivization.Subspace F V) : Set (Projectivization F V)) at hmem
  rwa [Projectivization.Subspace.bot_coe] at hmem

/-- At least one read is always needed to recover a projective point $P$: $1 \le \tau_P(g)(\omega)$,
since the empty prefix spans $\bot$. -/
theorem one_le_recoveryStoppingTime {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]
    (g : ι → Projectivization F V) (P : Projectivization F V) (ω : ℕ → ι) :
    1 ≤ recoveryStoppingTime g P ω := by
  have h0 : ((0 : ℕ) : ℕ∞) < recoveryStoppingTime g P ω := by
    rw [natCast_lt_recoveryStoppingTime_iff, show Set.Iio (0 : ℕ) = ∅ by ext; simp,
      Set.image_empty, Set.image_empty]
    exact not_mem_span_empty P
  exact Order.one_le_iff_pos.mpr h0

private lemma image_Iio_eq_range_fin {ι : Type*} (ω : ℕ → ι) (t : ℕ) :
    ω '' Set.Iio t = Set.range (fun k : Fin t ↦ ω k) := by
  ext i; simp only [Set.mem_image, Set.mem_Iio, Set.mem_range]
  exact ⟨fun ⟨k, hk, hω⟩ ↦ ⟨⟨k, hk⟩, hω⟩, fun ⟨⟨k, hk⟩, hω⟩ ↦ ⟨k, hk, hω⟩⟩

private lemma measurableSet_not_mem_span_Iio {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Countable ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    (g : ι → Projectivization F V) (P : Projectivization F V) (t : ℕ) :
    MeasurableSet {ω : ℕ → ι | P ∉ Projectivization.Subspace.span (g '' (ω '' Set.Iio t))} := by
  let π : (ℕ → ι) → (Fin t → ι) := fun ω k ↦ ω k
  have hπ : Measurable π := Measurable.of_eval fun k ↦ measurable_pi_apply (k : ℕ)
  let U : Set (Fin t → ι) := {w : Fin t → ι | P ∉ Projectivization.Subspace.span (g '' Set.range w)}
  have hU : MeasurableSet U := by
    rw [show U = ⋃ w ∈ U, {w} by ext; simp]
    refine MeasurableSet.biUnion (Set.to_countable U) fun w _ ↦ ?_
    rw [show ({w} : Set (Fin t → ι)) = ⋂ k : Fin t, (fun u : Fin t → ι ↦ u k) ⁻¹' {w k} by
      ext; simp [funext_iff]]
    exact MeasurableSet.iInter fun k ↦
      measurable_pi_apply k (MeasurableSet.of_discrete (s := ({w k} : Set ι)))
  rw [show {ω : ℕ → ι | P ∉ Projectivization.Subspace.span (g '' (ω '' Set.Iio t))} = π ⁻¹' U by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, π, U, image_Iio_eq_range_fin]]
  exact hπ hU

/-- The stopping time `recoveryStoppingTime g P` is measurable with respect to the product
$\sigma$-algebra on $\mathbb{N} \to \iota$. -/
theorem measurable_recoveryStoppingTime {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Countable ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    (g : ι → Projectivization F V) (P : Projectivization F V) :
    Measurable (recoveryStoppingTime g P) := by
  classical
  intro S _
  have hdecomp : recoveryStoppingTime g P ⁻¹' S =
      (⋃ m ∈ {k : ℕ | (k : ℕ∞) ∈ S}, {ω : ℕ → ι | recoveryStoppingTime g P ω = (m : ℕ∞)}) ∪
        (if (⊤ : ℕ∞) ∈ S then {ω : ℕ → ι | recoveryStoppingTime g P ω = ⊤} else ∅) := by
    ext ω; simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq]
    cases h : recoveryStoppingTime g P ω with
    | top => split_ifs with htop <;> simp [htop, h]
    | coe m =>
      refine ⟨fun hm ↦ Or.inl ⟨m, hm, rfl⟩, ?_⟩
      rintro (⟨k, hk, hkeq⟩ | htop)
      · exact Nat.cast_injective hkeq ▸ hk
      · split_ifs at htop
        · rw [Set.mem_ofPred_eq, h] at htop; exact False.elim (ENat.natCast_ne_top m htop)
        · exact False.elim htop
  have hle : ∀ m : ℕ, MeasurableSet {ω : ℕ → ι | recoveryStoppingTime g P ω ≤ (m : ℕ∞)} :=
    fun m ↦ by
      rw [show {ω : ℕ → ι | recoveryStoppingTime g P ω ≤ (m : ℕ∞)} =
        {ω : ℕ → ι | P ∉ Projectivization.Subspace.span (g '' (ω '' Set.Iio m))}ᶜ by
          ext; simp [recoveryStoppingTime_le_natCast_iff]]
      exact (measurableSet_not_mem_span_Iio g P m).compl
  have heq_nat : ∀ m : ℕ, MeasurableSet {ω : ℕ → ι | recoveryStoppingTime g P ω = (m : ℕ∞)} := by
    rintro (_ | m)
    · rw [show {ω : ℕ → ι | recoveryStoppingTime g P ω = ((0 : ℕ) : ℕ∞)} = ∅ by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro h0; have h1 := one_le_recoveryStoppingTime g P ω; rw [h0] at h1; norm_cast at h1]
      exact .empty
    · rw [show {ω : ℕ → ι | recoveryStoppingTime g P ω = ((m + 1 : ℕ) : ℕ∞)} =
          {ω : ℕ → ι | recoveryStoppingTime g P ω ≤ ((m + 1 : ℕ) : ℕ∞)} \
            {ω : ℕ → ι | recoveryStoppingTime g P ω ≤ (m : ℕ∞)} by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, not_le]
        refine ⟨fun h ↦ ⟨h.le, by rw [h]; norm_cast; omega⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
        cases hω : recoveryStoppingTime g P ω with
        | top => rw [hω] at h1; exact False.elim ((ENat.natCast_lt_top (m + 1)).not_ge h1)
        | coe k => rw [hω] at h1 h2; norm_cast at h1 h2 ⊢; omega]
      exact (hle (m + 1)).diff (hle m)
  have htop_meas : MeasurableSet {ω : ℕ → ι | recoveryStoppingTime g P ω = ⊤} := by
    rw [show {ω : ℕ → ι | recoveryStoppingTime g P ω = ⊤} =
        ⋂ m : ℕ, {ω : ℕ → ι | (m : ℕ∞) < recoveryStoppingTime g P ω} by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      cases recoveryStoppingTime g P ω with
      | top => simp
      | coe k => simp only [ENat.natCast_ne_top, false_iff, not_forall, not_lt]; exact ⟨k, le_rfl⟩]
    exact MeasurableSet.iInter fun m ↦
      setOf_natCast_lt_recoveryStoppingTime g P m ▸ measurableSet_not_mem_span_Iio g P m
  rw [hdecomp]
  refine (MeasurableSet.biUnion (Set.to_countable _) fun m _ ↦ heq_nat m).union ?_
  split_ifs; exacts [htop_meas, .empty]

private lemma enat_toENNReal_eq_tsum_indicator (x : ℕ∞) :
    (x : ENNReal) = ∑' t : ℕ, if (t : ℕ∞) < x then (1 : ENNReal) else 0 := by
  cases x with
  | top =>
    simp only [ENat.toENNReal_top, ENat.natCast_lt_top, ite_true]
    exact (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
  | coe n =>
    rw [tsum_eq_sum (s := Finset.range n) fun t ht ↦ ite_eq_right (by
      rw [Finset.mem_range, not_lt] at ht; norm_cast; omega)]
    rw [Finset.sum_congr rfl fun t ht ↦ ite_eq_left (by
      rw [Finset.mem_range] at ht; exact_mod_cast ht)]
    simp

/-- Layer-cake (tail-sum) identity for the Lebesgue integral of `recoveryStoppingTime` with respect
to `iidUniformMeasure ι`. -/
theorem lintegral_recoveryStoppingTime_eq_tsum {F V ι : Type*} [Field F] [AddCommGroup V]
    [Module F V] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    (g : ι → Projectivization F V) (P : Projectivization F V) :
    ∫⁻ ω, (recoveryStoppingTime g P ω : ENNReal) ∂(iidUniformMeasure ι) =
      ∑' t : ℕ, iidUniformMeasure ι {ω : ℕ → ι | (t : ℕ∞) < recoveryStoppingTime g P ω} := by
  classical
  let f : ℕ → (ℕ → ι) → ENNReal := fun t ↦
    {ω : ℕ → ι | (t : ℕ∞) < recoveryStoppingTime g P ω}.indicator (fun _ ↦ 1)
  have hmeas : ∀ t : ℕ, MeasurableSet {ω : ℕ → ι | (t : ℕ∞) < recoveryStoppingTime g P ω} :=
    fun t ↦ setOf_natCast_lt_recoveryStoppingTime g P t ▸ measurableSet_not_mem_span_Iio g P t
  have hpoint : ∀ ω : ℕ → ι, (recoveryStoppingTime g P ω : ENNReal) = ∑' t : ℕ, f t ω := fun ω ↦ by
    rw [enat_toENNReal_eq_tsum_indicator]; exact tsum_congr fun t ↦ by simp [f, Set.indicator_apply]
  simp_rw [hpoint]
  rw [MeasureTheory.lintegral_tsum fun t ↦ (measurable_const.indicator (hmeas t)).aemeasurable]
  exact tsum_congr fun t ↦ by rw [MeasureTheory.lintegral_indicator (hmeas t)]; simp

/-- When $P$ does not lie in the projective span of $\mathrm{range}(g)$, every tail probability is
$1$ and the Lebesgue expectation of `recoveryStoppingTime` is $\top$. -/
theorem lintegral_recoveryStoppingTime_eq_top_of_not_mem_span {F V ι : Type*} [Field F]
    [AddCommGroup V] [Module F V] [Fintype ι] [Nonempty ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] {g : ι → Projectivization F V} {P : Projectivization F V}
    (hP : P ∉ Projectivization.Subspace.span (Set.range g)) :
    ∫⁻ ω, (recoveryStoppingTime g P ω : ENNReal) ∂(iidUniformMeasure ι) = ⊤ := by
  rw [lintegral_recoveryStoppingTime_eq_tsum]
  have htail : ∀ t : ℕ,
      iidUniformMeasure ι {ω : ℕ → ι | (t : ℕ∞) < recoveryStoppingTime g P ω} = 1 := fun t ↦ by
    rw [show {ω : ℕ → ι | (t : ℕ∞) < recoveryStoppingTime g P ω} = Set.univ from Set.ext fun ω ↦ by
      simp only [setOf_natCast_lt_recoveryStoppingTime, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact fun hm ↦ hP (Projectivization.Subspace.span_le_span (Set.image_subset_range _ _) hm)]
    exact MeasureTheory.measure_univ
  simp_rw [htail]; exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

/-- When $P$ lies in the projective span of $\mathrm{range}(g)$, the Lebesgue expectation of
`recoveryStoppingTime` is strictly finite. -/
theorem lintegral_recoveryStoppingTime_lt_top_of_mem_span {F V ι : Type*} [Field F]
    [AddCommGroup V] [Module F V] [Fintype ι] [Nonempty ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] {g : ι → Projectivization F V} {P : Projectivization F V}
    (hP : P ∈ Projectivization.Subspace.span (Set.range g)) :
    ∫⁻ ω, (recoveryStoppingTime g P ω : ENNReal) ∂(iidUniformMeasure ι) < ⊤ := by
  classical
  rw [lintegral_recoveryStoppingTime_eq_tsum]
  let N := Fintype.card ι
  have hN_pos : 0 < N := Fintype.card_pos
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hN_pos) with hN1 | hN2
  · have hsub : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp hN1.symm.le
    rw [tsum_eq_single 0 fun t ht ↦ by
      rw [show {ω : ℕ → ι | (t : ℕ∞) < recoveryStoppingTime g P ω} = ∅ from Set.ext fun ω ↦ by
        simp only [setOf_natCast_lt_recoveryStoppingTime, Set.mem_ofPred_eq,
          Set.mem_empty_iff_false, iff_false, not_not]
        have hrng : g '' (ω '' Set.Iio t) = Set.range g := by
          ext Q; simp only [Set.mem_image, Set.mem_Iio, Set.mem_range]
          exact ⟨fun ⟨i, _, hQ⟩ ↦ ⟨i, hQ⟩, fun ⟨i, hQ⟩ ↦
            ⟨ω 0, ⟨0, Nat.pos_of_ne_zero ht, rfl⟩, Subsingleton.elim (ω 0) i ▸ hQ⟩⟩
        rwa [hrng]]
      exact MeasureTheory.measure_empty]
    exact lt_of_le_of_lt MeasureTheory.prob_le_one ENNReal.one_lt_top
  · let r : ENNReal := ((N - 1 : ℕ) : ENNReal) / (N : ENNReal)
    have hr_lt : r < 1 := by
      rw [ENNReal.div_lt_iff (Or.inl (Nat.cast_ne_zero.mpr hN_pos.ne'))
        (Or.inl (ENNReal.natCast_ne_top N)), one_mul]
      norm_cast; omega
    have hbound : ∀ t : ℕ,
        iidUniformMeasure ι {ω : ℕ → ι | (t : ℕ∞) < recoveryStoppingTime g P ω} ≤
          (N : ENNReal) * r ^ t := fun t ↦ by
      let Q : (Fin t → ι) → Prop := fun w ↦ P ∉ Projectivization.Subspace.span (g '' Set.range w)
      rw [setOf_natCast_lt_recoveryStoppingTime, show
        {ω : ℕ → ι | P ∉ Projectivization.Subspace.span (g '' (ω '' Set.Iio t))} =
          {ω : ℕ → ι | Q (fun k : Fin t ↦ ω k)} by
            ext; simp only [Set.mem_ofPred_eq, image_Iio_eq_range_fin, Q],
        iidUniformMeasure_prefixPred]
      have hbad_sub : Finset.univ.filter Q ⊆ Finset.univ.biUnion
          (fun i₀ : ι ↦ Finset.univ.filter (fun w : Fin t → ι ↦ i₀ ∉ Set.range w)) := fun w hw ↦ by
        have hns : ¬ Function.Surjective w := fun hs ↦
          (Finset.mem_filter.mp hw).2 (by simpa [Set.range_eq_univ.mpr hs] using hP)
        rw [Function.Surjective] at hns; push Not at hns; obtain ⟨i₀, hi₀⟩ := hns
        exact Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ _, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, fun ⟨k, hk⟩ ↦ hi₀ k hk⟩⟩
      have hcard_avoid : ∀ i₀ : ι,
          (Finset.univ.filter (fun w : Fin t → ι ↦ i₀ ∉ Set.range w)).card = (N - 1) ^ t :=
        fun i₀ ↦ by
          rw [show Finset.univ.filter (fun w : Fin t → ι ↦ i₀ ∉ Set.range w) =
            Fintype.piFinset (fun _ : Fin t ↦ Finset.univ.erase i₀) by
              ext; simp [Fintype.mem_piFinset, Set.mem_range, eq_comm]]
          rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ]
      have hcard_le : (Finset.univ.filter Q).card ≤ N * (N - 1) ^ t :=
        (Finset.card_le_card hbad_sub).trans <| Finset.card_biUnion_le.trans_eq <| by
          simp_rw [hcard_avoid, Finset.sum_const, Finset.card_univ, smul_eq_mul]; rfl
      calc ((Finset.univ.filter Q).card : ENNReal) / (N : ENNReal) ^ t
          ≤ ((N * (N - 1) ^ t : ℕ) : ENNReal) / (N : ENNReal) ^ t :=
            ENNReal.div_le_div_right (by exact_mod_cast hcard_le) _
        _ = (N : ENNReal) * r ^ t := by
            dsimp only [r]
            rw [Nat.cast_mul, Nat.cast_pow, mul_div_assoc, div_eq_mul_inv, div_eq_mul_inv, mul_pow,
              ENNReal.inv_pow]
    calc ∑' t : ℕ, iidUniformMeasure ι {ω : ℕ → ι | (t : ℕ∞) < recoveryStoppingTime g P ω}
        ≤ ∑' t : ℕ, (N : ENNReal) * r ^ t := tsum_le_tsum hbound
      _ = (N : ENNReal) * ∑' t : ℕ, r ^ t := ENNReal.tsum_mul_left
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.natCast_ne_top N).lt_top
          (tsum_geometric_lt_top.mpr hr_lt)

private lemma map_univ_val_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) :
    Multiset.map e (Finset.univ : Finset α).val = (Finset.univ : Finset β).val :=
  congr_arg Finset.val (by ext b; simp : Finset.univ.map e.toEmbedding = Finset.univ)

/-- Every multiset `G` admits an enumeration indexed by `Fin G.card`. -/
theorem exists_enumeration_fin {α : Type*} (G : Multiset α) :
    ∃ g : Fin G.card → α, Multiset.map g (Finset.univ : Finset (Fin G.card)).val = G := by
  refine Quotient.inductionOn G fun l ↦ ?_
  change ∃ g : Fin l.length → α, Multiset.map g (Finset.univ : Finset (Fin l.length)).val = ↑l
  refine ⟨l.get, ?_⟩
  rw [show (Finset.univ : Finset (Fin l.length)).val = ↑(List.finRange l.length) from rfl,
    Multiset.map_coe, ← List.ofFn_eq_map, List.ofFn_get]

private lemma exists_equiv_of_map_univ_eq {α ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {g₁ : ι₁ → α} {g₂ : ι₂ → α}
    (h : Multiset.map g₁ (Finset.univ : Finset ι₁).val =
      Multiset.map g₂ (Finset.univ : Finset ι₂).val) :
    ∃ σ : ι₁ ≃ ι₂, ∀ i : ι₁, g₂ (σ i) = g₁ i := by
  classical
  have hcard : Fintype.card ι₁ = Fintype.card ι₂ := by
    simpa only [Multiset.card_map, Finset.card_val, Finset.card_univ] using
      congr_arg Multiset.card h
  let e₁ : ι₁ ≃ Fin (Fintype.card ι₁) := Fintype.equivFin ι₁
  let e₂ : ι₂ ≃ Fin (Fintype.card ι₁) := (Fintype.equivFin ι₂).trans (finCongr hcard.symm)
  suffices ∀ (n : ℕ) (f₁ f₂ : Fin n → α),
      Multiset.map f₁ (Finset.univ : Finset (Fin n)).val =
        Multiset.map f₂ (Finset.univ : Finset (Fin n)).val →
      ∃ τ : Fin n ≃ Fin n, ∀ k : Fin n, f₂ (τ k) = f₁ k by
    obtain ⟨τ, hτ⟩ := this (Fintype.card ι₁) (g₁ ∘ e₁.symm) (g₂ ∘ e₂.symm) (by
      rw [← Multiset.map_map, map_univ_val_equiv e₁.symm, ← Multiset.map_map,
        map_univ_val_equiv e₂.symm, h])
    exact ⟨e₁.trans (τ.trans e₂.symm), fun i ↦ by simpa [Function.comp_apply] using hτ (e₁ i)⟩
  intro n; induction n with
  | zero => exact fun _ _ _ ↦ ⟨Equiv.refl _, fun k ↦ k.elim0⟩
  | succ n ih =>
    intro f₁ f₂ hmap
    have huniv : ∀ f : Fin (n + 1) → α,
        Multiset.map f (Finset.univ : Finset (Fin (n + 1))).val =
          f 0 ::ₘ Multiset.map (f ∘ Fin.succ) (Finset.univ : Finset (Fin n)).val := fun f ↦ by
      have hfin : (Finset.univ : Finset (Fin (n + 1))).val =
          0 ::ₘ Multiset.map Fin.succ (Finset.univ : Finset (Fin n)).val := by
        change ↑(List.finRange (n + 1)) =
          (0 : Fin (n + 1)) ::ₘ Multiset.map Fin.succ ↑(List.finRange n)
        rw [List.finRange_succ, Multiset.map_coe, Multiset.cons_coe]
      rw [hfin, Multiset.map_cons, Multiset.map_map]
    have hmem : f₁ 0 ∈ Multiset.map f₂ (Finset.univ : Finset (Fin (n + 1))).val :=
      hmap ▸ huniv f₁ ▸ Multiset.mem_cons_self (f₁ 0) _
    obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hmem
    let π : Fin (n + 1) ≃ Fin (n + 1) := Equiv.swap 0 j
    let f₂' : Fin (n + 1) → α := f₂ ∘ π
    have hcons : f₁ 0 ::ₘ Multiset.map (f₁ ∘ Fin.succ) (Finset.univ : Finset (Fin n)).val =
        f₁ 0 ::ₘ Multiset.map (f₂' ∘ Fin.succ) (Finset.univ : Finset (Fin n)).val := by
      rw [← huniv f₁, hmap, show Multiset.map f₂ (Finset.univ : Finset (Fin (n + 1))).val =
        Multiset.map f₂' (Finset.univ : Finset (Fin (n + 1))).val by
          dsimp only [f₂']; rw [← Multiset.map_map, map_univ_val_equiv π],
        huniv f₂', show f₂' 0 = f₁ 0 by simp [f₂', π, hj]]
    obtain ⟨τ₀, hτ₀⟩ := ih (f₁ ∘ Fin.succ) (f₂' ∘ Fin.succ)
      (Multiset.cons_inj_right (f₁ 0) |>.mp hcons)
    let τ_lift : Fin (n + 1) ≃ Fin (n + 1) :=
      { toFun := Fin.cases 0 (fun i ↦ (τ₀ i).succ)
        invFun := Fin.cases 0 (fun i ↦ (τ₀.symm i).succ)
        left_inv := fun k ↦ Fin.cases rfl (fun i ↦ by simp) k
        right_inv := fun k ↦ Fin.cases rfl (fun i ↦ by simp) k }
    exact ⟨τ_lift.trans π, fun k ↦ Fin.cases (by simp [τ_lift, π, hj])
      (fun i ↦ by simpa [τ_lift, f₂', Function.comp_apply] using hτ₀ i) k⟩

private lemma lintegral_recoveryStoppingTime_congr_equiv {F V ι₁ ι₂ : Type*} [Field F]
    [AddCommGroup V] [Module F V] [Fintype ι₁] [Nonempty ι₁] [MeasurableSpace ι₁]
    [DiscreteMeasurableSpace ι₁] [Fintype ι₂] [Nonempty ι₂] [MeasurableSpace ι₂]
    [DiscreteMeasurableSpace ι₂] {g₁ : ι₁ → Projectivization F V}
    {g₂ : ι₂ → Projectivization F V} (σ : ι₁ ≃ ι₂) (hσ : ∀ i : ι₁, g₂ (σ i) = g₁ i)
    (P : Projectivization F V) :
    ∫⁻ ω, (recoveryStoppingTime g₁ P ω : ENNReal) ∂(iidUniformMeasure ι₁) =
      ∫⁻ ω, (recoveryStoppingTime g₂ P ω : ENNReal) ∂(iidUniformMeasure ι₂) := by
  classical
  rw [lintegral_recoveryStoppingTime_eq_tsum, lintegral_recoveryStoppingTime_eq_tsum]
  refine tsum_congr fun t ↦ ?_
  let Q₁ : (Fin t → ι₁) → Prop := fun w ↦ P ∉ Projectivization.Subspace.span (g₁ '' Set.range w)
  let Q₂ : (Fin t → ι₂) → Prop := fun w ↦ P ∉ Projectivization.Subspace.span (g₂ '' Set.range w)
  rw [setOf_natCast_lt_recoveryStoppingTime, setOf_natCast_lt_recoveryStoppingTime,
    show {ω : ℕ → ι₁ | P ∉ Projectivization.Subspace.span (g₁ '' (ω '' Set.Iio t))} =
      {ω : ℕ → ι₁ | Q₁ (fun k : Fin t ↦ ω k)} by
        ext; simp only [Set.mem_ofPred_eq, image_Iio_eq_range_fin, Q₁],
    show {ω : ℕ → ι₂ | P ∉ Projectivization.Subspace.span (g₂ '' (ω '' Set.Iio t))} =
      {ω : ℕ → ι₂ | Q₂ (fun k : Fin t ↦ ω k)} by
        ext; simp only [Set.mem_ofPred_eq, image_Iio_eq_range_fin, Q₂],
    iidUniformMeasure_prefixPred, iidUniformMeasure_prefixPred, Fintype.card_congr σ]
  congr 2
  refine Finset.card_bij (fun w _ ↦ σ ∘ w) (fun w hw ↦ ?_)
    (fun _ _ _ _ h ↦ funext fun k ↦ σ.injective (congr_fun h k)) (fun w hw ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Q₁, Q₂] at hw ⊢
    rwa [Set.range_comp, ← Set.image_comp, show g₂ ∘ σ = g₁ from funext hσ]
  · refine ⟨σ.symm ∘ w, ?_, funext fun k ↦ σ.apply_symm_apply (w k)⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Q₁, Q₂] at hw ⊢
    rwa [Set.range_comp, ← Set.image_comp,
      show g₁ ∘ σ.symm = g₂ from funext fun j ↦ by rw [Function.comp_apply, ← hσ,
        σ.apply_symm_apply]]

/-- Expected recovery read count $\mathbb{E}[\tau_P(\mathscr{G})] \in \mathbb{R}$ for a target
projective point $P$ under i.i.d. uniform sampling with replacement from a multiset $\mathscr{G}$
of projective points (returning $0$ when $\mathscr{G} = 0$ or when $P \notin \langle \mathscr{G}
\rangle$, where the stopping-time integral is $\top$). -/
noncomputable def multisetRecoveryExpectation {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (P : Projectivization F V) (G : Multiset (Projectivization F V)) : ℝ := by
  classical
  exact if hG : G = 0 then 0
  else
    let _ : Nonempty (Fin G.card) := Fin.pos_iff_nonempty.mp (Multiset.card_pos.mpr hG)
    let _ : MeasurableSpace (Fin G.card) := ⊤
    let _ : DiscreteMeasurableSpace (Fin G.card) := ⟨fun _ ↦ trivial⟩
    let g : Fin G.card → Projectivization F V := (exists_enumeration_fin G).choose
    (∫⁻ ω, (recoveryStoppingTime g P ω : ENNReal) ∂(iidUniformMeasure (Fin G.card))).toReal

/-- Explicit unfolding of `multisetRecoveryExpectation` on the empty multiset. -/
@[simp, grind =]
theorem multisetRecoveryExpectation_zero {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (P : Projectivization F V) :
    multisetRecoveryExpectation P (0 : Multiset (Projectivization F V)) = 0 := by
  simp [multisetRecoveryExpectation]

/-- Enumeration invariance of `multisetRecoveryExpectation`: for any nonempty finite index type
$\iota$ with the discrete $\sigma$-algebra and any enumeration $g : \iota \to \mathbb{P}_F(V)$ of
$\mathscr{G}$, the real expectation of `recoveryStoppingTime g P` under `iidUniformMeasure ι`
equals `multisetRecoveryExpectation P G`. -/
theorem expected_recoveryStoppingTime_eq_multisetRecoveryExpectation {F V ι : Type*} [Field F]
    [AddCommGroup V] [Module F V] [Fintype ι] [Nonempty ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] {g : ι → Projectivization F V} (P : Projectivization F V)
    {G : Multiset (Projectivization F V)}
    (hg : Multiset.map g (Finset.univ : Finset ι).val = G) :
    (∫⁻ ω, (recoveryStoppingTime g P ω : ENNReal) ∂(iidUniformMeasure ι)).toReal =
      multisetRecoveryExpectation P G := by
  classical
  have hG : G ≠ 0 := hg ▸ Multiset.card_pos.mp (by simp [Fintype.card_pos])
  rw [multisetRecoveryExpectation, dite_eq_right hG]
  let _ : Nonempty (Fin G.card) := Fin.pos_iff_nonempty.mp (Multiset.card_pos.mpr hG)
  let mFin : MeasurableSpace (Fin G.card) := ⊤
  let dFin : DiscreteMeasurableSpace (Fin G.card) := ⟨fun _ ↦ trivial⟩
  let g₀ : Fin G.card → Projectivization F V := (exists_enumeration_fin G).choose
  obtain ⟨σ, hσ⟩ := exists_equiv_of_map_univ_eq
    (hg.trans (exists_enumeration_fin G).choose_spec.symm)
  exact congr_arg ENNReal.toReal
    (@lintegral_recoveryStoppingTime_congr_equiv F V ι (Fin G.card) _ _ _ _ _ _ _ _ _ mFin dFin
      g g₀ σ hσ P)

/-- Projective linear-equivalence invariance of `multisetRecoveryExpectation`. -/
theorem multisetRecoveryExpectation_mapEquiv {F V W : Type*} [Field F] [AddCommGroup V]
    [Module F V] [AddCommGroup W] [Module F W] (e : V ≃ₗ[F] W) (P : Projectivization F V)
    (G : Multiset (Projectivization F V)) :
    multisetRecoveryExpectation (Projectivization.mapEquiv e P)
        (G.map (Projectivization.mapEquiv e)) =
      multisetRecoveryExpectation P G := by
  by_cases hG : G = 0
  · subst hG; simp
  · let _ : Nonempty (Fin G.card) := Fin.pos_iff_nonempty.mp (Multiset.card_pos.mpr hG)
    let _ : MeasurableSpace (Fin G.card) := ⊤
    let _ : DiscreteMeasurableSpace (Fin G.card) := ⟨fun _ ↦ trivial⟩
    obtain ⟨g, hg⟩ := exists_enumeration_fin G
    have hge : Multiset.map (Projectivization.mapEquiv e ∘ g)
        (Finset.univ : Finset (Fin G.card)).val = G.map (Projectivization.mapEquiv e) := by
      rw [← Multiset.map_map, hg]
    rw [← expected_recoveryStoppingTime_eq_multisetRecoveryExpectation _ hge,
      ← expected_recoveryStoppingTime_eq_multisetRecoveryExpectation P hg]
    congr 1
    refine MeasureTheory.lintegral_congr fun ω ↦ congr_arg ENat.toENNReal ?_
    rw [recoveryStoppingTime_def, recoveryStoppingTime_def]; congr 1; ext t
    refine exists_congr fun m ↦ and_congr_right fun _ ↦ ?_
    rw [Set.image_comp]
    let S := g '' (ω '' Set.Iio m)
    have hspan : Projectivization.Subspace.span (Projectivization.mapEquiv e '' S) =
        Projectivization.Subspace.map e.toLinearMap e.injective
          (Projectivization.Subspace.span S) := by
      apply le_antisymm
      · rw [Projectivization.Subspace.span_le_subspace_iff, Projectivization.Subspace.coe_map]
        exact Set.image_mono (Projectivization.Subspace.subset_span S)
      · rw [Projectivization.Subspace.map_le_iff_le_comap,
          Projectivization.Subspace.span_le_subspace_iff]
        intro Q hQ
        rw [SetLike.mem_coe, Projectivization.Subspace.mem_comap_iff]
        exact Projectivization.Subspace.subset_span _ ⟨Q, hQ, rfl⟩
    rw [hspan]
    change Projectivization.mapEquiv e P ∈
      (Projectivization.Subspace.map e.toLinearMap e.injective
        (Projectivization.Subspace.span S) : Set (Projectivization F W)) ↔ _
    rw [Projectivization.Subspace.coe_map]
    change Projectivization.mapEquiv e P ∈
      Projectivization.mapEquiv e '' (Projectivization.Subspace.span S : Set _) ↔ _
    rw [Set.mem_image_equiv, Equiv.symm_apply_apply]; rfl

/-- Worst-case expected recovery read count
$M(\mathscr{G}) := \max_{i \in \kappa} \mathbb{E}[\tau_{P_i}(\mathscr{G})]$ across a nonempty finite
family $P : \kappa \to \mathbb{P}_F(V)$ of target points. -/
noncomputable def worstCaseRecoveryExpectation {F V κ : Type*} [Field F] [AddCommGroup V]
    [Module F V] [Fintype κ] [Nonempty κ] (P : κ → Projectivization F V)
    (G : Multiset (Projectivization F V)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ multisetRecoveryExpectation (P i) G)

/-- Explicit unfolding of `worstCaseRecoveryExpectation`. -/
theorem worstCaseRecoveryExpectation_def {F V κ : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Fintype κ] [Nonempty κ] (P : κ → Projectivization F V)
    (G : Multiset (Projectivization F V)) :
    worstCaseRecoveryExpectation P G =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ multisetRecoveryExpectation (P i) G) := by
  rfl

/-- Each target point's recovery expectation is bounded above by `worstCaseRecoveryExpectation`. -/
theorem multisetRecoveryExpectation_le_worstCase {F V κ : Type*} [Field F] [AddCommGroup V]
    [Module F V] [Fintype κ] [Nonempty κ] (P : κ → Projectivization F V)
    (G : Multiset (Projectivization F V)) (i : κ) :
    multisetRecoveryExpectation (P i) G ≤ worstCaseRecoveryExpectation P G :=
  Finset.le_sup' (fun j ↦ multisetRecoveryExpectation (P j) G) (Finset.mem_univ i)

/-- `worstCaseRecoveryExpectation P G ≤ c` if and only if every target point's recovery expectation
is at most $c$. -/
@[grind =]
theorem worstCaseRecoveryExpectation_le_iff {F V κ : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Fintype κ] [Nonempty κ] {P : κ → Projectivization F V}
    {G : Multiset (Projectivization F V)} {c : ℝ} :
    worstCaseRecoveryExpectation P G ≤ c ↔
      ∀ i : κ, multisetRecoveryExpectation (P i) G ≤ c := by
  rw [worstCaseRecoveryExpectation_def, Finset.sup'_le_iff]; simp

/-- When all target points have identical recovery expectation $c$, the worst-case recovery
expectation equals $c$. -/
theorem worstCaseRecoveryExpectation_eq_of_const {F V κ : Type*} [Field F] [AddCommGroup V]
    [Module F V] [Fintype κ] [Nonempty κ] {P : κ → Projectivization F V}
    {G : Multiset (Projectivization F V)} {c : ℝ}
    (h : ∀ i : κ, multisetRecoveryExpectation (P i) G = c) :
    worstCaseRecoveryExpectation P G = c :=
  le_antisymm (worstCaseRecoveryExpectation_le_iff.mpr fun i ↦ (h i).le) <|
    let ⟨i₀⟩ := ‹Nonempty κ›
    (h i₀).symm.trans_le (multisetRecoveryExpectation_le_worstCase P G i₀)

/-! ### 2. Subset-Spanning Counts and Harmonic/Beta Expectation Identities -/

/-- The number $\alpha_P(\mathscr{G}, s)$ of $s$-submultisets of $\mathscr{G}$ whose projective span
contains $P$. -/
noncomputable def alphaCount {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (P : Projectivization F V) (G : Multiset (Projectivization F V)) (s : ℕ) : ℕ := by
  classical
  exact ((G.powersetCard s).filter (fun A ↦ P ∈ Projectivization.Subspace.span {Q | Q ∈ A})).card

/-- Explicit unfolding of `alphaCount`. -/
theorem alphaCount_def {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (P : Projectivization F V) (G : Multiset (Projectivization F V)) (s : ℕ) :
    alphaCount P G s =
      by classical exact
        ((G.powersetCard s).filter
          (fun A ↦ P ∈ Projectivization.Subspace.span {Q | Q ∈ A})).card := by
  rfl

/-- The number $\beta_P(\mathscr{G}, s)$ of $s$-submultisets of $\mathscr{G}$ whose projective span
does not contain $P$. -/
noncomputable def betaCount {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (P : Projectivization F V) (G : Multiset (Projectivization F V)) (s : ℕ) : ℕ := by
  classical
  exact ((G.powersetCard s).filter (fun A ↦ P ∉ Projectivization.Subspace.span {Q | Q ∈ A})).card

/-- Explicit unfolding of `betaCount`. -/
theorem betaCount_def {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (P : Projectivization F V) (G : Multiset (Projectivization F V)) (s : ℕ) :
    betaCount P G s =
      by classical exact
        ((G.powersetCard s).filter
          (fun A ↦ P ∉ Projectivization.Subspace.span {Q | Q ∈ A})).card := by
  rfl

/-- Every $s$-submultiset of $\mathscr{G}$ either spans $P$ or avoids $P$:
$\alpha_P(\mathscr{G}, s) + \beta_P(\mathscr{G}, s) = \binom{|\mathscr{G}|}{s}$. -/
theorem alphaCount_add_betaCount {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (P : Projectivization F V) (G : Multiset (Projectivization F V)) (s : ℕ) :
    alphaCount P G s + betaCount P G s = G.card.choose s := by
  classical
  rw [alphaCount_def, betaCount_def]
  have hc := congr_arg Multiset.card (Multiset.filter_add_not
    (fun A ↦ P ∈ Projectivization.Subspace.span {Q | Q ∈ A}) (G.powersetCard s))
  rwa [Multiset.card_add, Multiset.card_powersetCard] at hc

/-- Complementary relation $\beta_P(\mathscr{G}, s) = \binom{|\mathscr{G}|}{s} -
\alpha_P(\mathscr{G}, s)$. -/
theorem betaCount_eq_choose_sub_alphaCount {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (P : Projectivization F V) (G : Multiset (Projectivization F V)) (s : ℕ) :
    betaCount P G s = G.card.choose s - alphaCount P G s := by
  have := alphaCount_add_betaCount P G s; omega

/-- For $s = 0$, the unique empty submultiset spans $\bot$ and never contains $P$. -/
@[simp, grind =]
theorem betaCount_zero {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (P : Projectivization F V) (G : Multiset (Projectivization F V)) :
    betaCount P G 0 = 1 := by
  classical
  rw [betaCount_def, Multiset.powersetCard_zero_left, Multiset.filter_singleton,
    ite_eq_left (by simpa using not_mem_span_empty P), Multiset.card_singleton]

private lemma mem_span_singleton_iff_eq {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (P Q : Projectivization F V) :
    P ∈ Projectivization.Subspace.span {Q} ↔ P = Q := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ Projectivization.Subspace.subset_span {Q} rfl⟩
  have hle : P.submodule ≤ Q.submodule := by
    rw [← Projectivization.Subspace.submodule_span_singleton P,
      ← Projectivization.Subspace.submodule_span_singleton Q]
    exact Projectivization.Subspace.submodule.monotone
      (Projectivization.Subspace.span_le_subspace_iff.mpr (Set.singleton_subset_iff.mpr h))
  have hdimQ : Module.finrank F Q.submodule = 1 := Projectivization.finrank_submodule Q
  have _ : FiniteDimensional F Q.submodule := Module.finite_of_finrank_eq_succ hdimQ
  exact Projectivization.submodule_injective <| Submodule.eq_of_le_of_finrank_eq hle
    ((Projectivization.finrank_submodule P).trans hdimQ.symm)

/-- For $s = 1$, a singleton submultiset $\{Q\}$ avoids $P$ in its span iff $Q \ne P$. -/
@[simp, grind =]
theorem betaCount_one {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [DecidableEq (Projectivization F V)] (P : Projectivization F V)
    (G : Multiset (Projectivization F V)) :
    betaCount P G 1 = G.card - G.count P := by
  classical
  rw [betaCount_def, Multiset.powersetCard_one, Multiset.filter_map, Multiset.card_map]
  have hfilt : G.filter
      ((fun A ↦ P ∉ Projectivization.Subspace.span {R | R ∈ A}) ∘ singleton) =
      G.filter (· ≠ P) := Multiset.filter_congr fun Q _ ↦ by
    dsimp only [Function.comp_apply]
    rw [show {R : Projectivization F V | R ∈ ({Q} : Multiset _)} = {Q} by ext; simp,
      mem_span_singleton_iff_eq, eq_comm]
  rw [hfilt]
  have hadd := congr_arg Multiset.card (Multiset.filter_add_not (Eq P) G)
  rw [Multiset.card_add, ← Multiset.count_eq_card_filter_eq] at hadd
  have heq : G.filter (fun Q ↦ ¬ P = Q) = G.filter (· ≠ P) :=
    Multiset.filter_congr fun _ _ ↦ ne_comm
  rw [heq] at hadd; omega

/-- Specialization of `betaCount` to the underlying multiset of a `Finset` $S$. -/
theorem betaCount_coe_finset {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (P : Projectivization F V) (S : Finset (Projectivization F V)) (s : ℕ) :
    betaCount P S.val s =
      by classical exact ((S.powersetCard s).filter
        (fun A : Finset (Projectivization F V) ↦
          P ∉ Projectivization.Subspace.span (A : Set (Projectivization F V)))).card := by
  classical
  rw [betaCount_def, ← Finset.map_val_val_powersetCard, Multiset.filter_map, Multiset.card_map,
    ← Finset.card_val, Finset.filter_val]
  exact congr_arg Multiset.card (Multiset.filter_congr fun A _ ↦ by simp)

/-- Combinatorial identity expressing `betaCount P G s` as the number of $s$-element subsets of
indices whose image does not span $P$. -/
theorem betaCount_eq_card_powersetCard_univ {F V ι : Type*} [Field F] [AddCommGroup V]
    [Module F V] [Fintype ι] (g : ι → Projectivization F V)
    (P : Projectivization F V) {G : Multiset (Projectivization F V)}
    (hg : Multiset.map g (Finset.univ : Finset ι).val = G) (s : ℕ) :
    betaCount P G s = by
      classical exact (((Finset.univ : Finset ι).powersetCard s).filter
        (fun I : Finset ι ↦ P ∉ Projectivization.Subspace.span (g '' (I : Set ι)))).card := by
  classical
  subst hg
  rw [betaCount_def, Multiset.powersetCard_map,
    ← Finset.map_val_val_powersetCard (Finset.univ : Finset ι) s, Multiset.map_map,
    Multiset.filter_map, Multiset.card_map, ← Finset.card_val, Finset.filter_val]
  congr 1; refine Multiset.filter_congr fun I _ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [show {Q : Projectivization F V | Q ∈ Multiset.map g I.val} = g '' (I : Set ι) by ext; simp]

private lemma card_words_with_exact_image {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : Finset ι) (t : ℕ) :
    ((Finset.univ.filter (fun w : Fin t → ι ↦ Finset.univ.image w = I)).card : ℝ) =
      ∑ J ∈ I.powerset, (-1 : ℝ) ^ (I.card - J.card) * (J.card : ℝ) ^ t := by
  have hpart : ∀ J : Finset ι, Fintype.piFinset (fun _ : Fin t ↦ J) =
      J.powerset.biUnion
        (fun K ↦ Finset.univ.filter (fun w : Fin t → ι ↦ Finset.univ.image w = K)) :=
    fun J ↦ Finset.ext fun w ↦ by
      simp only [Fintype.mem_piFinset, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨fun hw ↦ ⟨Finset.univ.image w, Finset.image_subset_iff.mpr fun k _ ↦ hw k, rfl⟩,
        fun ⟨_, hKJ, h⟩ k ↦ hKJ (h ▸ Finset.mem_image_of_mem w (Finset.mem_univ k))⟩
  have hdisj : ∀ J : Finset ι, (↑J.powerset : Set (Finset ι)).PairwiseDisjoint
      (fun K ↦ Finset.univ.filter (fun w : Fin t → ι ↦ Finset.univ.image w = K)) :=
    fun _ _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ hw₁ hw₂ ↦
      hne ((Finset.mem_filter.mp hw₁).2.symm.trans (Finset.mem_filter.mp hw₂).2)
  have hrhs : ∑ J ∈ I.powerset, (-1 : ℝ) ^ (I.card - J.card) * (J.card : ℝ) ^ t =
      ∑ K ∈ I.powerset, (∑ J ∈ I.powerset.filter (K ⊆ ·), (-1 : ℝ) ^ (I.card - J.card)) *
        ((Finset.univ.filter (fun w : Fin t → ι ↦ Finset.univ.image w = K)).card : ℝ) := by
    calc ∑ J ∈ I.powerset, (-1 : ℝ) ^ (I.card - J.card) * (J.card : ℝ) ^ t
        = ∑ J ∈ I.powerset, ∑ K ∈ J.powerset, (-1 : ℝ) ^ (I.card - J.card) *
            ((Finset.univ.filter (fun w : Fin t → ι ↦ Finset.univ.image w = K)).card : ℝ) :=
          Finset.sum_congr rfl fun J _ ↦ by
            rw [show (J.card : ℝ) ^ t = ((Fintype.piFinset (fun _ : Fin t ↦ J)).card : ℝ) by
              rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
                Nat.cast_pow], hpart J, Finset.card_biUnion (hdisj J), Nat.cast_sum, Finset.mul_sum]
      _ = ∑ J ∈ I.powerset, ∑ K ∈ I.powerset, if K ⊆ J then (-1 : ℝ) ^ (I.card - J.card) *
            ((Finset.univ.filter (fun w : Fin t → ι ↦ Finset.univ.image w = K)).card : ℝ) else 0 :=
          Finset.sum_congr rfl fun J hJ ↦ by
            rw [← Finset.sum_filter]; congr 1; ext K
            simp only [Finset.mem_powerset, Finset.mem_filter]
            exact ⟨fun h ↦ ⟨h.trans (Finset.mem_powerset.mp hJ), h⟩, fun h ↦ h.2⟩
      _ = ∑ K ∈ I.powerset, ∑ J ∈ I.powerset, if K ⊆ J then (-1 : ℝ) ^ (I.card - J.card) *
            ((Finset.univ.filter (fun w : Fin t → ι ↦ Finset.univ.image w = K)).card : ℝ) else 0 :=
          Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun K _ ↦ by rw [← Finset.sum_filter, Finset.sum_mul]
  rw [hrhs, Finset.sum_eq_single I]
  · rw [show I.powerset.filter (I ⊆ ·) = {I} by
      ext J; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ ↦ Finset.Subset.antisymm h1 h2, fun h ↦ ⟨h.le, h.symm.le⟩⟩,
      Finset.sum_singleton, Nat.sub_self, pow_zero, one_mul]
  · intro K hKI hne
    have hK_sub : K ⊆ I := Finset.mem_powerset.mp hKI
    have hne_sdiff : (I \ K).Nonempty := Finset.nonempty_iff_ne_empty.mpr
      (Finset.sdiff_eq_empty_iff_subset.not.mpr fun hIK ↦ hne (Finset.Subset.antisymm hK_sub hIK))
    have hbij : (∑ J ∈ I.powerset.filter (K ⊆ ·), (-1 : ℝ) ^ (I.card - J.card)) =
        ∑ D ∈ (I \ K).powerset, (-1 : ℝ) ^ ((I \ K).card - D.card) := by
      refine Finset.sum_bij (fun J _ ↦ J \ K) (fun J hJ ↦ ?_) (fun J₁ hJ₁ J₂ hJ₂ h ↦ ?_)
        (fun D hD ↦ ?_) (fun J hJ ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_powerset] at hJ ⊢
        exact Finset.sdiff_subset_sdiff hJ.1 le_rfl
      · simp only [Finset.mem_filter] at hJ₁ hJ₂
        rw [← Finset.sdiff_union_of_subset hJ₁.2, h, Finset.sdiff_union_of_subset hJ₂.2]
      · simp only [Finset.mem_powerset] at hD
        exact ⟨D ∪ K, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          (Finset.union_subset (hD.trans Finset.sdiff_subset) hK_sub), Finset.subset_union_right⟩,
          Finset.union_sdiff_cancel_right (Disjoint.mono_left hD disjoint_sdiff_self_left)⟩
      · simp only [Finset.mem_filter, Finset.mem_powerset] at hJ
        rw [Finset.card_sdiff_of_subset hK_sub, Finset.card_sdiff_of_subset hJ.2]
        have := Finset.card_le_card hJ.1; have := Finset.card_le_card hJ.2; congr 1; omega
    have halt : (∑ D ∈ (I \ K).powerset, (-1 : ℝ) ^ ((I \ K).card - D.card)) = 0 := by
      rw [Finset.sum_powerset_apply_card (fun m ↦ (-1 : ℝ) ^ ((I \ K).card - m))]
      have hflip : (∑ m ∈ Finset.range ((I \ K).card + 1),
          ((I \ K).card.choose m) • (-1 : ℝ) ^ ((I \ K).card - m)) =
          (-1 : ℝ) ^ (I \ K).card *
            ((∑ m ∈ Finset.range ((I \ K).card + 1),
              ((-1 : ℤ) ^ m * ((I \ K).card.choose m : ℤ))) : ℤ) := by
        push_cast; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [Finset.mem_range, Nat.lt_succ_iff] at hm; rw [nsmul_eq_mul]
        have hsign : (-1 : ℝ) ^ ((I \ K).card - m) = (-1 : ℝ) ^ (I \ K).card * (-1 : ℝ) ^ m := by
          have h1 : (-1 : ℝ) ^ (I \ K).card = (-1 : ℝ) ^ ((I \ K).card - m) * (-1 : ℝ) ^ m := by
            rw [← pow_add, Nat.sub_add_cancel hm]
          rw [h1, mul_assoc, ← sq, ← pow_mul, mul_comm m 2, pow_mul, neg_one_sq, one_pow, mul_one]
        rw [hsign]; ring
      rw [hflip, Int.alternating_sum_range_choose_of_ne (Finset.card_ne_zero.mpr hne_sdiff),
        Int.cast_zero, mul_zero]
    rw [hbij, halt, zero_mul]
  · exact fun hnot ↦ False.elim (hnot (Finset.mem_powerset.mpr le_rfl))

private lemma partial_fraction_alt_choose :
    ∀ (s : ℕ) (X : ℝ), (∀ k ≤ s, X ≠ (k : ℝ)) →
      (∑ j ∈ Finset.range (s + 1), (-1 : ℝ) ^ (s - j) * (s.choose j : ℝ) / (X - (j : ℝ))) =
        (Nat.factorial s : ℝ) / ∏ k ∈ Finset.range (s + 1), (X - (k : ℝ))
  | 0, X, _ => by simp
  | s + 1, X, hX => by
    have hX1 : ∀ k ≤ s, X - 1 ≠ (k : ℝ) := fun k hk hsub ↦
      hX (k + 1) (Nat.succ_le_succ hk) (by push_cast; linarith)
    have hsplit : (∑ j ∈ Finset.range (s + 2),
          (-1 : ℝ) ^ (s + 1 - j) * ((s + 1).choose j : ℝ) / (X - (j : ℝ))) =
        -(∑ j ∈ Finset.range (s + 1), (-1 : ℝ) ^ (s - j) * (s.choose j : ℝ) / (X - (j : ℝ))) +
        (∑ j ∈ Finset.range (s + 1),
          (-1 : ℝ) ^ (s - j) * (s.choose j : ℝ) / ((X - 1) - (j : ℝ))) := by
      rw [Finset.sum_range_succ' _ (s + 1)]
      simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.cast_zero,
        sub_zero]
      have hterm : ∀ j ∈ Finset.range (s + 1),
          (-1 : ℝ) ^ (s + 1 - (j + 1)) * ((s + 1).choose (j + 1) : ℝ) / (X - ((j + 1 : ℕ) : ℝ)) =
            (-1 : ℝ) ^ (s + 1 - (j + 1)) * (s.choose (j + 1) : ℝ) / (X - ((j + 1 : ℕ) : ℝ)) +
              (-1 : ℝ) ^ (s - j) * (s.choose j : ℝ) / ((X - 1) - (j : ℝ)) := fun j _ ↦ by
        rw [Nat.choose_succ_succ s j, Nat.cast_add, Nat.succ_sub_succ_eq_sub,
          show X - ((j + 1 : ℕ) : ℝ) = (X - 1) - (j : ℝ) by push_cast; ring]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      have hsum1 : (∑ x ∈ Finset.range (s + 1),
            (-1 : ℝ) ^ (s + 1 - (x + 1)) * (s.choose (x + 1) : ℝ) / (X - ((x + 1 : ℕ) : ℝ))) +
            (-1 : ℝ) ^ (s + 1) / X =
          -(∑ j ∈ Finset.range (s + 1),
            (-1 : ℝ) ^ (s - j) * (s.choose j : ℝ) / (X - (j : ℝ))) := by
        rw [← Finset.sum_neg_distrib]
        conv_rhs =>
          rw [Finset.sum_range_succ' _ s]
          simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.cast_zero,
            sub_zero]
        rw [Finset.sum_range_succ _ s, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self s)]
        simp only [Nat.cast_zero, mul_zero, zero_div, add_zero]
        have hcongr : (∑ x ∈ Finset.range s,
            (-1 : ℝ) ^ (s + 1 - (x + 1)) * (s.choose (x + 1) : ℝ) / (X - ((x + 1 : ℕ) : ℝ))) =
            ∑ k ∈ Finset.range s,
              -((-1 : ℝ) ^ (s - (k + 1)) * (s.choose (k + 1) : ℝ) / (X - ((k + 1 : ℕ) : ℝ))) :=
          Finset.sum_congr rfl fun k hk ↦ by
            rw [Finset.mem_range] at hk
            rw [show s + 1 - (k + 1) = (s - (k + 1)) + 1 by omega, pow_succ]; ring
        rw [hcongr, pow_succ]; ring
      linarith
    rw [hsplit, partial_fraction_alt_choose s X (fun k hk ↦ hX k (Nat.le_succ_of_le hk)),
      partial_fraction_alt_choose s (X - 1) hX1]
    have hprod0 : (∏ k ∈ Finset.range (s + 2), (X - (k : ℝ))) =
        (∏ k ∈ Finset.range (s + 1), (X - (k : ℝ))) * (X - ((s + 1 : ℕ) : ℝ)) :=
      Finset.prod_range_succ _ (s + 1)
    have hprod1 : (∏ k ∈ Finset.range (s + 2), (X - (k : ℝ))) =
        X * ∏ k ∈ Finset.range (s + 1), ((X - 1) - (k : ℝ)) := by
      rw [Finset.prod_range_succ' _ (s + 1), mul_comm, Nat.cast_zero, sub_zero]
      exact congr_arg (X * ·) (Finset.prod_congr rfl fun k _ ↦ by push_cast; ring)
    have hP0_ne : (∏ k ∈ Finset.range (s + 1), (X - (k : ℝ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k hk ↦ sub_ne_zero.mpr
        (hX k (Nat.le_succ_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))))
    have hP1_ne : (∏ k ∈ Finset.range (s + 1), ((X - 1) - (k : ℝ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k hk ↦ sub_ne_zero.mpr
        (hX1 k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    have hPfull_ne : (∏ k ∈ Finset.range (s + 2), (X - (k : ℝ))) ≠ 0 :=
      hprod0 ▸ mul_ne_zero hP0_ne (sub_ne_zero.mpr (hX (s + 1) le_rfl))
    rw [eq_div_iff hPfull_ne, add_mul, neg_mul]
    have ht1 : (Nat.factorial s : ℝ) / (∏ k ∈ Finset.range (s + 1), (X - (k : ℝ))) *
        (∏ k ∈ Finset.range (s + 2), (X - (k : ℝ))) =
        (Nat.factorial s : ℝ) * (X - ((s + 1 : ℕ) : ℝ)) := by
      rw [hprod0, ← mul_assoc, div_mul_cancel₀ _ hP0_ne]
    have ht2 : (Nat.factorial s : ℝ) / (∏ k ∈ Finset.range (s + 1), ((X - 1) - (k : ℝ))) *
        (∏ k ∈ Finset.range (s + 2), (X - (k : ℝ))) =
        (Nat.factorial s : ℝ) * X := by
      rw [hprod1, mul_comm X, ← mul_assoc, div_mul_cancel₀ _ hP1_ne]
    rw [ht1, ht2, Nat.factorial_succ]
    push_cast; ring

private lemma tsum_card_words_exact_image_div_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : Finset ι) (hI_pos : 1 ≤ I.card) (hI_lt : I.card ≤ Fintype.card ι - 1) :
    (∑' t : ℕ, ((Finset.univ.filter
        (fun w : Fin t → ι ↦ Finset.univ.image w = I)).card : ℝ) / (Fintype.card ι : ℝ) ^ t) =
      1 / ((Fintype.card ι - 1).choose I.card : ℝ) := by
  let N := Fintype.card ι
  let s := I.card
  have hN_gt : s < N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hterm : ∀ t : ℕ, ((Finset.univ.filter
      (fun w : Fin t → ι ↦ Finset.univ.image w = I)).card : ℝ) / (Fintype.card ι : ℝ) ^ t =
      ∑ J ∈ I.powerset, (-1 : ℝ) ^ (s - J.card) * ((J.card : ℝ) / (N : ℝ)) ^ t := fun t ↦ by
    rw [card_words_with_exact_image I t, Finset.sum_div]
    exact Finset.sum_congr rfl fun J _ ↦ by rw [mul_div_assoc, div_pow]
  rw [tsum_congr hterm]
  have hsummable : ∀ J ∈ I.powerset,
      Summable (fun t : ℕ ↦ (-1 : ℝ) ^ (s - J.card) * ((J.card : ℝ) / (N : ℝ)) ^ t) :=
    fun J hJ ↦ (summable_geometric_of_abs_lt_one (by
      rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)), div_lt_one hN_pos]
      exact_mod_cast lt_of_le_of_lt
        (Finset.card_le_card (Finset.mem_powerset.mp hJ)) hN_gt)).mul_left _
  rw [Summable.tsum_finsetSum hsummable]
  have heval_geom : ∀ J ∈ I.powerset,
      (∑' t : ℕ, (-1 : ℝ) ^ (s - J.card) * ((J.card : ℝ) / (N : ℝ)) ^ t) =
        (N : ℝ) * ((-1 : ℝ) ^ (s - J.card) / ((N : ℝ) - (J.card : ℝ))) := fun J hJ ↦ by
    have hJ_lt : (J.card : ℝ) < (N : ℝ) := by
      exact_mod_cast lt_of_le_of_lt (Finset.card_le_card (Finset.mem_powerset.mp hJ)) hN_gt
    rw [tsum_mul_left, tsum_geometric_of_lt_one
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ((div_lt_one hN_pos).mpr hJ_lt)]
    have hsub_ne : (N : ℝ) - (J.card : ℝ) ≠ 0 := by linarith
    field_simp [hN_pos.ne', hsub_ne]
  rw [Finset.sum_congr rfl heval_geom, ← Finset.mul_sum,
    Finset.sum_powerset_apply_card (f := fun j ↦ (-1 : ℝ) ^ (s - j) / ((N : ℝ) - (j : ℝ))),
    show (∑ j ∈ Finset.range (s + 1), s.choose j • ((-1 : ℝ) ^ (s - j) / ((N : ℝ) - (j : ℝ)))) =
      ∑ j ∈ Finset.range (s + 1), (-1 : ℝ) ^ (s - j) * (s.choose j : ℝ) / ((N : ℝ) - (j : ℝ)) from
        Finset.sum_congr rfl fun _ _ ↦ by rw [nsmul_eq_mul]; ring,
    partial_fraction_alt_choose s (N : ℝ) (fun k hk ↦ by
      have : (k : ℝ) < (N : ℝ) := by exact_mod_cast lt_of_le_of_lt hk hN_gt
      linarith)]
  have hprod_desc : (∏ k ∈ Finset.range (s + 1), ((N : ℝ) - (k : ℝ))) =
      (N : ℝ) * ((Nat.factorial s : ℝ) * ((N - 1).choose s : ℝ)) := by
    rw [Finset.prod_range_succ' _ s, mul_comm, Nat.cast_zero, sub_zero,
      show ((Nat.factorial s : ℝ) * ((N - 1).choose s : ℝ)) = ((N - 1).descFactorial s : ℝ) by
        exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose (N - 1) s).symm,
      Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    refine congr_arg ((N : ℝ) * ·) (Finset.prod_congr rfl fun k hk ↦ ?_)
    rw [Finset.mem_range] at hk
    rw [show N - 1 - k = N - (k + 1) by omega, Nat.cast_sub (by omega : k + 1 ≤ N)]
  have hfac_ne : (Nat.factorial s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
  have hch_ne : ((N - 1).choose s : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  rw [hprod_desc]; dsimp only [N, s] at hN_pos hfac_ne hch_ne ⊢
  field_simp [hN_pos.ne', hfac_ne, hch_ne]

/-- **Subset-avoidance expectation formula** (`lem:alfabeta`, Eq. (`eq:beta`)): when $P$ lies in
the projective span of $\mathscr{G}$, the expected recovery read count satisfies
$\mathbb{E}[\tau_P(\mathscr{G})] = 1 + \sum_{s=1}^{|\mathscr{G}|-1}
\beta_P(\mathscr{G}, s) / \binom{|\mathscr{G}|-1}{s}$. -/
theorem multisetRecoveryExpectation_eq_one_add_sum_beta {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] {P : Projectivization F V}
    {G : Multiset (Projectivization F V)}
    (hP : P ∈ Projectivization.Subspace.span {Q | Q ∈ G}) :
    multisetRecoveryExpectation P G =
      1 + ∑ s ∈ Finset.Icc 1 (G.card - 1),
        (betaCount P G s : ℝ) / ((G.card - 1).choose s : ℝ) := by
  classical
  have hG : G ≠ 0 := fun h0 ↦ not_mem_span_empty P (by
    rw [h0, show {Q : Projectivization F V | Q ∈ (0 : Multiset _)} = ∅ by ext; simp] at hP
    exact hP)
  have hN_pos : 0 < G.card := Multiset.card_pos.mpr hG
  let _ : Nonempty (Fin G.card) := Fin.pos_iff_nonempty.mp hN_pos
  let _ : MeasurableSpace (Fin G.card) := ⊤
  let _ : DiscreteMeasurableSpace (Fin G.card) := ⟨fun _ ↦ trivial⟩
  obtain ⟨g, hg⟩ := exists_enumeration_fin G
  have hP_range : P ∈ Projectivization.Subspace.span (Set.range g) := by
    have hrng : Set.range g = {Q | Q ∈ G} := by
      ext Q
      simp only [Set.mem_range, Set.mem_ofPred_eq]
      refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun hQ ↦ ?_⟩
      · rw [← hg, Multiset.mem_map]
        exact ⟨i, Finset.mem_val.mpr (Finset.mem_univ i), hi⟩
      · rw [← hg, Multiset.mem_map] at hQ
        obtain ⟨i, _, hi⟩ := hQ
        exact ⟨i, hi⟩
    rwa [hrng]
  rw [← expected_recoveryStoppingTime_eq_multisetRecoveryExpectation P hg,
    lintegral_recoveryStoppingTime_eq_tsum,
    ENNReal.tsum_toReal_eq fun _ ↦ MeasureTheory.measure_ne_top _ _]
  let badSets : Finset (Finset (Fin G.card)) := Finset.univ.powerset.filter
    (fun I ↦ P ∉ Projectivization.Subspace.span (g '' (I : Set (Fin G.card))))
  have htail_real : ∀ t : ℕ,
      (iidUniformMeasure (Fin G.card)
        {ω : ℕ → Fin G.card | (t : ℕ∞) < recoveryStoppingTime g P ω}).toReal =
        ∑ I ∈ badSets, ((Finset.univ.filter
          (fun w : Fin t → Fin G.card ↦ Finset.univ.image w = I)).card : ℝ) /
            (G.card : ℝ) ^ t := fun t ↦ by
    let Q : (Fin t → Fin G.card) → Prop :=
      fun w ↦ P ∉ Projectivization.Subspace.span (g '' Set.range w)
    rw [setOf_natCast_lt_recoveryStoppingTime, show
      {ω : ℕ → Fin G.card | P ∉ Projectivization.Subspace.span (g '' (ω '' Set.Iio t))} =
        {ω : ℕ → Fin G.card | Q (fun k : Fin t ↦ ω k)} by
          ext; simp only [Set.mem_ofPred_eq, image_Iio_eq_range_fin, Q],
      iidUniformMeasure_prefixPred, ENNReal.toReal_div, ENNReal.toReal_natCast,
      ENNReal.toReal_pow, ENNReal.toReal_natCast, Fintype.card_fin]
    have hpart_w : Finset.univ.filter Q = badSets.biUnion
        (fun I ↦ Finset.univ.filter (fun w : Fin t → Fin G.card ↦ Finset.univ.image w = I)) := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, badSets,
        Finset.mem_powerset, Finset.subset_univ, Q]
      refine ⟨fun hw ↦ ⟨Finset.univ.image w, ?_, rfl⟩, ?_⟩
      · simpa [Finset.coe_image] using hw
      · rintro ⟨I, hI, hIw⟩
        rw [← hIw] at hI
        simpa [Finset.coe_image] using hI
    have hdisj_w : (↑badSets : Set (Finset (Fin G.card))).PairwiseDisjoint
        (fun I ↦ Finset.univ.filter (fun w : Fin t → Fin G.card ↦ Finset.univ.image w = I)) :=
      fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ hw₁ hw₂ ↦
        hne ((Finset.mem_filter.mp hw₁).2.symm.trans (Finset.mem_filter.mp hw₂).2)
    rw [hpart_w, Finset.card_biUnion hdisj_w, Nat.cast_sum, Finset.sum_div]
  simp_rw [htail_real]
  have hI_lt_card : ∀ I ∈ badSets, I.card < G.card := fun I hI ↦ by
    have hle : I.card ≤ G.card := by simpa using Finset.card_le_univ I
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have huniv : I = Finset.univ := Finset.eq_univ_of_card I (by simpa using heq)
    exact (Finset.mem_filter.mp hI).2 (by simpa [huniv] using hP_range)
  have hsummable_I : ∀ I ∈ badSets, Summable (fun t : ℕ ↦
      ((Finset.univ.filter (fun w : Fin t → Fin G.card ↦ Finset.univ.image w = I)).card : ℝ) /
        (G.card : ℝ) ^ t) := fun I hI ↦ by
    have hlt := hI_lt_card I hI
    let r : ℝ := ((G.card - 1 : ℕ) : ℝ) / (G.card : ℝ)
    have hr_sum : Summable (fun t : ℕ ↦ r ^ t) :=
      summable_geometric_of_lt_one (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        ((div_lt_one (Nat.cast_pos.mpr hN_pos)).mpr (by norm_cast; omega))
    refine Summable.of_nonneg_of_le
      (fun _ ↦ div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))
      (fun t ↦ ?_) hr_sum
    have hcard_le : (Finset.univ.filter
        (fun w : Fin t → Fin G.card ↦ Finset.univ.image w = I)).card ≤ (G.card - 1) ^ t :=
      (Finset.card_le_card fun w hw ↦ Fintype.mem_piFinset.mpr fun k ↦
        (Finset.mem_filter.mp hw).2 ▸ Finset.mem_image_of_mem w (Finset.mem_univ k)).trans <| by
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact Nat.pow_le_pow_left (by omega) t
    calc ((Finset.univ.filter
            (fun w : Fin t → Fin G.card ↦ Finset.univ.image w = I)).card : ℝ) / (G.card : ℝ) ^ t
        ≤ (((G.card - 1) ^ t : ℕ) : ℝ) / (G.card : ℝ) ^ t :=
          div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) (pow_nonneg (Nat.cast_nonneg _) _)
      _ = r ^ t := by rw [Nat.cast_pow, div_pow]
  rw [Summable.tsum_finsetSum hsummable_I]
  have hempty_mem : (∅ : Finset (Fin G.card)) ∈ badSets := by
    simp only [badSets, Finset.mem_filter, Finset.mem_powerset, Finset.empty_subset, true_and,
      Finset.coe_empty, Set.image_empty]
    exact not_mem_span_empty P
  rw [← Finset.add_sum_erase _ _ hempty_mem]
  have hempty_tsum : (∑' t : ℕ, ((Finset.univ.filter
      (fun w : Fin t → Fin G.card ↦ Finset.univ.image w = ∅)).card : ℝ) /
        (G.card : ℝ) ^ t) = 1 := by
    rw [tsum_eq_single 0]
    · simp only [pow_zero, div_one]
      rw [show Finset.univ.filter (fun w : Fin 0 → Fin G.card ↦ Finset.univ.image w = ∅) =
        Finset.univ by ext; simp, Finset.card_univ, Fintype.card_fun]
      simp
    · intro t ht
      have hemp :
          Finset.univ.filter (fun w : Fin t → Fin G.card ↦ Finset.univ.image w = ∅) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro w _ hw
        rw [Finset.image_eq_empty] at hw
        exact (Finset.univ_nonempty_iff.mpr
          (Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero ht))).ne_empty hw
      rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
  rw [hempty_tsum]; congr 1
  let badCard (s : ℕ) : Finset (Finset (Fin G.card)) :=
    ((Finset.univ : Finset (Fin G.card)).powersetCard s).filter
      (fun I : Finset (Fin G.card) ↦
        P ∉ Projectivization.Subspace.span (g '' (I : Set (Fin G.card))))
  have herase_part : badSets.erase ∅ = (Finset.Icc 1 (G.card - 1)).biUnion badCard := by
    ext I; simp only [Finset.mem_erase, Finset.mem_biUnion, Finset.mem_Icc, badCard,
      Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    refine ⟨fun ⟨hne, hI⟩ ↦ ⟨I.card, ⟨Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne),
      by have := hI_lt_card I hI; omega⟩, rfl, (Finset.mem_filter.mp hI).2⟩, ?_⟩
    rintro ⟨s, ⟨hs1, _⟩, hIs, hbad⟩
    refine ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hbad⟩⟩
    intro hI0
    rw [hI0, Finset.card_empty] at hIs
    omega
  have hdisj_s : (↑(Finset.Icc 1 (G.card - 1)) : Set ℕ).PairwiseDisjoint badCard :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
      hne ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp h₁).1).2.symm.trans
        (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h₂).1).2)
  rw [herase_part, Finset.sum_biUnion hdisj_s]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Finset.mem_Icc] at hs
  have hconst : ∀ I ∈ badCard s,
      (∑' t : ℕ, ((Finset.univ.filter
        (fun w : Fin t → Fin G.card ↦ Finset.univ.image w = I)).card : ℝ) / (G.card : ℝ) ^ t) =
        1 / ((G.card - 1).choose s : ℝ) := fun I hI ↦ by
    have hcardI : I.card = s := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI).1).2
    have htsum := tsum_card_words_exact_image_div_pow I (hcardI ▸ hs.1)
      (by rw [Fintype.card_fin, hcardI]; exact hs.2)
    simpa [Fintype.card_fin, hcardI] using htsum
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_one_div,
    ← betaCount_eq_card_powersetCard_univ g P hg s]

/-- **Harmonic subset-spanning expectation formula** (Eq. (`eq:alpha`)): when $P$ lies in the
projective span of $\mathscr{G}$, the expected recovery read count satisfies
$\mathbb{E}[\tau_P(\mathscr{G})] = |\mathscr{G}| H_{|\mathscr{G}|} -
\sum_{s=1}^{|\mathscr{G}|-1} \alpha_P(\mathscr{G}, s) / \binom{|\mathscr{G}|-1}{s}$. -/
theorem multisetRecoveryExpectation_eq_harmonic_sub {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] {P : Projectivization F V}
    {G : Multiset (Projectivization F V)}
    (hP : P ∈ Projectivization.Subspace.span {Q | Q ∈ G}) :
    multisetRecoveryExpectation P G =
      (G.card : ℝ) * (harmonic G.card : ℝ) -
        ∑ s ∈ Finset.Icc 1 (G.card - 1),
          (alphaCount P G s : ℝ) / ((G.card - 1).choose s : ℝ) := by
  rw [multisetRecoveryExpectation_eq_one_add_sum_beta hP]
  have hG : G ≠ 0 := fun h0 ↦ not_mem_span_empty P (by
    rw [h0, show {Q : Projectivization F V | Q ∈ (0 : Multiset _)} = ∅ by ext; simp] at hP
    exact hP)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, G.card = m + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Multiset.card_pos.mpr hG).ne'
  have hratio : ∀ s ∈ Finset.Icc 1 m,
      ((m + 1).choose s : ℝ) / (m.choose s : ℝ) = ((m + 1 : ℕ) : ℝ) / ((m + 1 - s : ℕ) : ℝ) := by
    intro s hs; rw [Finset.mem_Icc] at hs
    have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : s ≤ m + 1)
    have h2 := Nat.choose_mul_factorial_mul_factorial hs.2
    have hsub_fac : (m + 1 - s).factorial = (m + 1 - s) * (m - s).factorial := by
      rw [show m + 1 - s = (m - s) + 1 by omega, Nat.factorial_succ]
    have hmul_nat : (m + 1).choose s * (m + 1 - s) * (s.factorial * (m - s).factorial) =
        (m + 1) * m.choose s * (s.factorial * (m - s).factorial) := by
      calc (m + 1).choose s * (m + 1 - s) * (s.factorial * (m - s).factorial)
          = (m + 1).choose s * s.factorial * (m + 1 - s).factorial := by rw [hsub_fac]; ring
        _ = (m + 1).factorial := h1
        _ = (m + 1) * m.factorial := Nat.factorial_succ m
        _ = (m + 1) * m.choose s * (s.factorial * (m - s).factorial) := by rw [← h2]; ring
    have hcross : (m + 1).choose s * (m + 1 - s) = (m + 1) * m.choose s :=
      Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) hmul_nat
    rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.choose_pos hs.2).ne')
      (Nat.cast_ne_zero.mpr (by omega))]
    exact_mod_cast hcross
  rw [hm, Nat.add_sub_cancel]
  have hsum_beta : (∑ s ∈ Finset.Icc 1 m, (betaCount P G s : ℝ) / (m.choose s : ℝ)) =
      (∑ s ∈ Finset.Icc 1 m, ((m + 1 : ℕ) : ℝ) / ((m + 1 - s : ℕ) : ℝ)) -
        ∑ s ∈ Finset.Icc 1 m, (alphaCount P G s : ℝ) / (m.choose s : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [← hratio s hs, ← sub_div]; congr 1
    have hab : (alphaCount P G s : ℝ) + (betaCount P G s : ℝ) = ((m + 1).choose s : ℝ) := by
      rw [← hm]; exact_mod_cast alphaCount_add_betaCount P G s
    linarith
  have hharm : (∑ s ∈ Finset.Icc 1 m, ((m + 1 : ℕ) : ℝ) / ((m + 1 - s : ℕ) : ℝ)) =
      ((m + 1 : ℕ) : ℝ) * (harmonic (m + 1) : ℝ) - 1 := by
    have hbij : (∑ s ∈ Finset.Icc 1 m, ((m + 1 : ℕ) : ℝ) / ((m + 1 - s : ℕ) : ℝ)) =
        ∑ i ∈ Finset.range m, ((m + 1 : ℕ) : ℝ) * (((i + 1 : ℕ) : ℝ))⁻¹ :=
      Finset.sum_bij (fun s _ ↦ m - s)
        (fun s hs ↦ by rw [Finset.mem_Icc] at hs; rw [Finset.mem_range]; omega)
        (fun s₁ hs₁ s₂ hs₂ h ↦ by rw [Finset.mem_Icc] at hs₁ hs₂; omega)
        (fun i hi ↦ ⟨m - i, Finset.mem_Icc.mpr ⟨by rw [Finset.mem_range] at hi; omega, by omega⟩,
          by rw [Finset.mem_range] at hi; omega⟩)
        (fun s hs ↦ by
          rw [Finset.mem_Icc] at hs
          rw [show m + 1 - s = m - s + 1 by omega, div_eq_mul_inv])
    rw [hbij, ← Finset.mul_sum, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast,
      show ((harmonic m : ℚ) : ℝ) = ∑ i ∈ Finset.range m, (((i + 1 : ℕ) : ℝ))⁻¹ by
        unfold harmonic; push_cast; rfl,
      mul_add, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))]
    ring
  rw [hsum_beta, hharm]; ring

end Papers.arxiv_2608_19550
