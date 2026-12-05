module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Whitmeyer, "By Law, Every Zero-Mean
   Risk Is the Difference of Two Equally Distributed Risks", arXiv:2607.05460 (v1),
   https://arxiv.org/abs/2607.05460. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Function.BanachFunctionSpace.RearrangementInvariant
public import PaperLib.MeasureTheory.Measure.Atomless
public import PaperLib.MeasureTheory.Measure.AtomlessTransport
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2607_05460.Regularity

/-!
# Realization on Atomless, Finite-Uniform, and Adequate Probability Spaces

We formalize the main theorem of `arXiv:2607.05460v1` (the nonatomic case of Lemma 1 in
Maccheroni, Marinacci, Wang, and Wu, 2025), together with its $\mathcal{L}^\infty$ and
$\mathcal{M}^\infty$ regularity corollaries (Footnote 1), the finite-uniform cyclic partial-sum
construction referenced in the closing paragraph, and the full maintained adequacy characterization
`IsAtomless P ∨ IsEqualMassAtomic P`.

## Main declarations

- `Papers.«arxiv-2607.05460».identDistrib_fst_snd_couplingMeasure`: pure law-level realization on
  $(\mathbb{R} \times \mathbb{R}, \nu)$ for any integrable mean-zero probability law $\mu$.
- `Papers.«arxiv-2607.05460».exists_identDistrib_sub_eq_law_of_isAtomless`: main theorem of
  `arXiv:2607.05460v1` on any atomless probability space $(S, P)$ (no standard Borel hypothesis
  on $S$), realizing $X, Y : S \to \mathbb{R}$ with $P_{(X, Y)} = \nu$, $X \stackrel{d}{=} Y$,
  and $P_{X - Y} = P_f$.
- `Papers.«arxiv-2607.05460».exists_identDistrib_sub_eq_law_memLp_top_of_isAtomless`,
  `Papers.«arxiv-2607.05460».exists_identDistrib_sub_eq_law_hasAllMoments_of_isAtomless`:
  $\mathcal{L}^\infty$ and $\mathcal{M}^\infty$ regularity refinements (Footnote 1).
- `Papers.«arxiv-2607.05460».exists_identDistrib_sub_eq_law_of_noAtoms`: standard Borel
  `NullSingletonClass` specialization.
- `Papers.«arxiv-2607.05460».cyclicPartialSum`,
  `Papers.«arxiv-2607.05460».cyclicPartialSumShift`,
  `Papers.«arxiv-2607.05460».exists_identDistrib_sub_eq_of_uniformOn_fin`,
  `Papers.«arxiv-2607.05460».exists_identDistrib_sub_eq_of_uniformOn_fintype`,
  `Papers.«arxiv-2607.05460».exists_identDistrib_sub_eq_of_isEqualMassAtomic`: finite-uniform and
  equal-mass purely atomic cyclic partial-sum constructions via `ProbabilityTheory.uniformOn` and
  `MeasureTheory.IsEqualMassAtomic`.
- `Papers.«arxiv-2607.05460».exists_identDistrib_sub_eq_law_of_adequate`: combined theorem under
  `IsAtomless P ∨ IsEqualMassAtomic P`.

## Source correspondence

- `zeromeanrisks.tex`, lines 34–36 (Abstract) and lines 41–56:
  realization of $X, Y$ on a nonatomic probability space $S$ with $P_{(X, Y)} = \nu$,
  $X \stackrel{d}{=} Y$, and $P_{X - Y} = P_f$.
- `zeromeanrisks.tex`, lines 59–69 (Footnote 1 and closing text):
  preservation of $\mathcal{L}^\infty$ and $\mathcal{M}^\infty$ under realization on $S$, the
  cyclic partial-sum construction in the finite-uniform case, and exhaustion of the maintained
  adequacy assumption (`IsAtomless P ∨ IsEqualMassAtomic P`).
-/

public section

namespace Papers.arxiv_2607_05460

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal unitInterval

/-! ### 1. Law-Level Realization on `(ℝ × ℝ, ν)` -/

/-- **Law-level theorem (`arXiv:2607.05460v1`, Abstract)**: for every integrable mean-zero
probability measure $\mu$ on $\mathbb{R}$, on the probability space
$(\mathbb{R} \times \mathbb{R}, \nu)$ with $\nu = \mathrm{couplingMeasure}(\mu)$, the coordinate
projections $X(u, v) = u$ and $Y(u, v) = v$ are identically distributed and satisfy
$\nu_{X - Y} = \mu$. -/
theorem identDistrib_fst_snd_couplingMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h_int : Integrable id μ) (h_zero : ∫ z, z ∂μ = 0) :
    IsProbabilityMeasure (couplingMeasure μ) ∧
      IdentDistrib (Prod.fst : ℝ × ℝ → ℝ) Prod.snd (couplingMeasure μ) (couplingMeasure μ) ∧
      (couplingMeasure μ).map (fun q ↦ q.1 - q.2) = μ := by
  refine ⟨isProbabilityMeasure_couplingMeasure h_int h_zero, ?_,
    map_sub_couplingMeasure h_int h_zero⟩
  exact ⟨measurable_fst.aemeasurable, measurable_snd.aemeasurable,
    map_fst_couplingMeasure_eq_map_snd μ⟩

/-! ### 2. Atomless Probability Spaces (`IsAtomless P`) -/

/-- **Main theorem (`arXiv:2607.05460v1`)**: on any atomless probability space $(S, P)$ (without
requiring $S$ to be standard Borel), every integrable mean-zero risk $f : S \to \mathbb{R}$ admits
measurable random variables $X, Y : S \to \mathbb{R}$ whose joint law is Whitmeyer's coupling
measure $\nu$, such that $X \stackrel{d}{=} Y$ and $P_{X - Y} = P_f$. -/
theorem exists_identDistrib_sub_eq_law_of_isAtomless {S : Type*} [MeasurableSpace S]
    {P : Measure S} [IsProbabilityMeasure P] [IsAtomless P]
    {f : S → ℝ} (hf_int : Integrable f P) (h_zero : ∫ ω, f ω ∂P = 0) :
    ∃ (X Y : S → ℝ),
      Measurable X ∧ Measurable Y ∧
      P.map (fun ω ↦ (X ω, Y ω)) = couplingMeasure (P.map f) ∧
      IdentDistrib X Y P P ∧
      P.map (fun ω ↦ X ω - Y ω) = P.map f := by
  have hf_aem : AEMeasurable f P := hf_int.aemeasurable
  have : IsProbabilityMeasure (P.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf_aem).mpr inferInstance
  have hμ_int : Integrable id (P.map f) :=
    (integrable_map_measure aestronglyMeasurable_id hf_aem).mpr hf_int
  have hμ_zero : ∫ z, z ∂P.map f = 0 := by
    change ∫ z : ℝ, id z ∂P.map f = 0
    rw [integral_map hf_aem aestronglyMeasurable_id]
    exact h_zero
  have : IsProbabilityMeasure (couplingMeasure (P.map f)) :=
    isProbabilityMeasure_couplingMeasure hμ_int hμ_zero
  obtain ⟨Z, hZ_meas, hZ_map⟩ :=
    IsAtomless.exists_measurable_map_eq P (couplingMeasure (P.map f))
  let X : S → ℝ := fun ω ↦ (Z ω).1
  let Y : S → ℝ := fun ω ↦ (Z ω).2
  have hX_meas : Measurable X := measurable_fst.comp hZ_meas
  have hY_meas : Measurable Y := measurable_snd.comp hZ_meas
  have hXY_eq : (fun ω ↦ (X ω, Y ω)) = Z := rfl
  have hXY_law : P.map (fun ω ↦ (X ω, Y ω)) = couplingMeasure (P.map f) := by
    rw [hXY_eq, hZ_map]
  have hX_law : P.map X = (couplingMeasure (P.map f)).map Prod.fst := by
    have hcomp : X = Prod.fst ∘ (fun ω ↦ (X ω, Y ω)) := rfl
    rw [hcomp, ← Measure.map_map measurable_fst (hX_meas.prodMk hY_meas), hXY_law]
  have hY_law : P.map Y = (couplingMeasure (P.map f)).map Prod.snd := by
    have hcomp : Y = Prod.snd ∘ (fun ω ↦ (X ω, Y ω)) := rfl
    rw [hcomp, ← Measure.map_map measurable_snd (hX_meas.prodMk hY_meas), hXY_law]
  have hXY_id : IdentDistrib X Y P P := by
    refine ⟨hX_meas.aemeasurable, hY_meas.aemeasurable, ?_⟩
    rw [hX_law, hY_law, map_fst_couplingMeasure_eq_map_snd]
  have hsub_law : P.map (fun ω ↦ X ω - Y ω) = P.map f := by
    have hsub_meas : Measurable fun q : ℝ × ℝ ↦ q.1 - q.2 := measurable_fst.sub measurable_snd
    have hcomp : (fun ω ↦ X ω - Y ω) = (fun q : ℝ × ℝ ↦ q.1 - q.2) ∘ (fun ω ↦ (X ω, Y ω)) := rfl
    rw [hcomp, ← Measure.map_map hsub_meas (hX_meas.prodMk hY_meas),
      hXY_law, map_sub_couplingMeasure hμ_int hμ_zero]
  exact ⟨X, Y, hX_meas, hY_meas, hXY_law, hXY_id, hsub_law⟩

/-- **$\mathcal{L}^\infty$ realization on atomless spaces (`arXiv:2607.05460v1`, Footnote 1)**: on
any atomless probability space $(S, P)$, any mean-zero risk $f \in \mathcal{L}^\infty(P)$ is
realized in law as $X - Y$ for identically distributed $X, Y \in \mathcal{L}^\infty(P)$. -/
theorem exists_identDistrib_sub_eq_law_memLp_top_of_isAtomless {S : Type*} [MeasurableSpace S]
    {P : Measure S} [IsProbabilityMeasure P] [IsAtomless P]
    {f : S → ℝ} (hf : MemLp f ⊤ P) (h_zero : ∫ ω, f ω ∂P = 0) :
    ∃ (X Y : S → ℝ),
      Measurable X ∧ Measurable Y ∧
      MemLp X ⊤ P ∧ MemLp Y ⊤ P ∧
      IdentDistrib X Y P P ∧
      P.map (fun ω ↦ X ω - Y ω) = P.map f := by
  obtain ⟨X, Y, hX_meas, hY_meas, hXY_law, hXY_id, hsub_law⟩ :=
    exists_identDistrib_sub_eq_law_of_isAtomless (hf.integrable le_top) h_zero
  obtain ⟨hX_lp, hY_lp⟩ :=
    memLp_top_of_map_eq_couplingMeasure hf h_zero hX_meas.aemeasurable hY_meas.aemeasurable hXY_law
  exact ⟨X, Y, hX_meas, hY_meas, hX_lp, hY_lp, hXY_id, hsub_law⟩

/-- **$\mathcal{M}^\infty$ realization on atomless spaces (`arXiv:2607.05460v1`, Footnote 1)**: on
any atomless probability space $(S, P)$, any mean-zero risk $f \in \mathcal{M}^\infty(P)$ is
realized in law as $X - Y$ for identically distributed $X, Y \in \mathcal{M}^\infty(P)$. -/
theorem exists_identDistrib_sub_eq_law_hasAllMoments_of_isAtomless {S : Type*} [MeasurableSpace S]
    {P : Measure S} [IsProbabilityMeasure P] [IsAtomless P]
    {f : S → ℝ} (hf : HasAllMoments f P) (h_zero : ∫ ω, f ω ∂P = 0) :
    ∃ (X Y : S → ℝ),
      Measurable X ∧ Measurable Y ∧
      HasAllMoments X P ∧ HasAllMoments Y P ∧
      IdentDistrib X Y P P ∧
      P.map (fun ω ↦ X ω - Y ω) = P.map f := by
  obtain ⟨X, Y, hX_meas, hY_meas, hXY_law, hXY_id, hsub_law⟩ :=
    exists_identDistrib_sub_eq_law_of_isAtomless hf.integrable h_zero
  obtain ⟨hX_m, hY_m⟩ :=
    hasAllMoments_of_map_eq_couplingMeasure hf h_zero hX_meas.aemeasurable hY_meas.aemeasurable
      hXY_law
  exact ⟨X, Y, hX_meas, hY_meas, hX_m, hY_m, hXY_id, hsub_law⟩

/-- Standard Borel specialization of `exists_identDistrib_sub_eq_law_of_isAtomless` via
`NullSingletonClass P` (equivalent to `IsAtomless P` on standard Borel spaces). -/
theorem exists_identDistrib_sub_eq_law_of_noAtoms {S : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] {P : Measure S} [IsProbabilityMeasure P] [NullSingletonClass P]
    {f : S → ℝ} (hf_int : Integrable f P) (h_zero : ∫ ω, f ω ∂P = 0) :
    ∃ (X Y : S → ℝ),
      Measurable X ∧ Measurable Y ∧
      P.map (fun ω ↦ (X ω, Y ω)) = couplingMeasure (P.map f) ∧
      IdentDistrib X Y P P ∧
      P.map (fun ω ↦ X ω - Y ω) = P.map f := by
  have : IsAtomless P := isAtomless_iff_nullSingletonClass.mpr inferInstance
  exact exists_identDistrib_sub_eq_law_of_isAtomless hf_int h_zero

/-- Standard Borel `NullSingletonClass` specialization of $\mathcal{L}^\infty$ realization. -/
theorem exists_identDistrib_sub_eq_law_memLp_top {S : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] {P : Measure S} [IsProbabilityMeasure P] [NullSingletonClass P]
    {f : S → ℝ} (hf : MemLp f ⊤ P) (h_zero : ∫ ω, f ω ∂P = 0) :
    ∃ (X Y : S → ℝ),
      Measurable X ∧ Measurable Y ∧
      MemLp X ⊤ P ∧ MemLp Y ⊤ P ∧
      IdentDistrib X Y P P ∧
      P.map (fun ω ↦ X ω - Y ω) = P.map f := by
  have : IsAtomless P := isAtomless_iff_nullSingletonClass.mpr inferInstance
  exact exists_identDistrib_sub_eq_law_memLp_top_of_isAtomless hf h_zero

/-- Standard Borel `NullSingletonClass` specialization of $\mathcal{M}^\infty$ realization. -/
theorem exists_identDistrib_sub_eq_law_hasAllMoments {S : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] {P : Measure S} [IsProbabilityMeasure P] [NullSingletonClass P]
    {f : S → ℝ} (hf : HasAllMoments f P) (h_zero : ∫ ω, f ω ∂P = 0) :
    ∃ (X Y : S → ℝ),
      Measurable X ∧ Measurable Y ∧
      HasAllMoments X P ∧ HasAllMoments Y P ∧
      IdentDistrib X Y P P ∧
      P.map (fun ω ↦ X ω - Y ω) = P.map f := by
  have : IsAtomless P := isAtomless_iff_nullSingletonClass.mpr inferInstance
  exact exists_identDistrib_sub_eq_law_hasAllMoments_of_isAtomless hf h_zero

/-! ### 3. Finite-Uniform and Equal-Mass Atomic Spaces (`IsEqualMassAtomic P`) -/

private theorem uniformOn_univ_eq_smul_count {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] :
    uniformOn (Set.univ : Set α) = (Fintype.card α : ℝ≥0∞)⁻¹ • Measure.count := by
  refine Measure.ext_of_singleton fun a ↦ ?_
  rw [uniformOn_univ, Measure.count_singleton, smul_apply, Measure.count_singleton, smul_eq_mul,
    mul_one, one_div]

private theorem isEqualMassAtomic_uniformOn_univ {α : Type*} [Finite α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] :
    IsEqualMassAtomic (uniformOn (Set.univ : Set α)) := by
  let := Fintype.ofFinite α
  rw [uniformOn_univ_eq_smul_count]
  exact IsEqualMassAtomic.smul (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))

/-- Cyclic partial sum $X(i) = \sum_{j \le i} f(j)$ on `Fin n` for the finite-uniform case
referenced in `arXiv:2607.05460v1` (line 69). -/
def cyclicPartialSum {n : ℕ} (f : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j ∈ Finset.Iic i, f j

theorem cyclicPartialSum_def {n : ℕ} (f : Fin n → ℝ) (i : Fin n) :
    cyclicPartialSum f i = ∑ j ∈ Finset.Iic i, f j :=
  (rfl)

/-- Shifted cyclic partial sum $Y(i) = X(i - 1 \bmod n)$ on `Fin n`. -/
def cyclicPartialSumShift {n : ℕ} [NeZero n] (f : Fin n → ℝ) (i : Fin n) : ℝ :=
  cyclicPartialSum f (i - 1)

theorem cyclicPartialSumShift_def {n : ℕ} [NeZero n] (f : Fin n → ℝ) (i : Fin n) :
    cyclicPartialSumShift f i = cyclicPartialSum f (i - 1) :=
  (rfl)

/-- Under Mathlib's uniform probability measure `uniformOn Set.univ` on `Fin n`,
`cyclicPartialSum f` and `cyclicPartialSumShift f` are identically distributed. -/
theorem identDistrib_cyclicPartialSum (n : ℕ) [NeZero n] (f : Fin n → ℝ) :
    IdentDistrib (cyclicPartialSum f) (cyclicPartialSumShift f)
      (uniformOn (Set.univ : Set (Fin n))) (uniformOn (Set.univ : Set (Fin n))) := by
  have hshift_meas : Measurable (fun i : Fin n ↦ i - 1) := measurable_of_finite _
  have hmap_count : (Measure.count : Measure (Fin n)).map (fun i : Fin n ↦ i - 1) =
      Measure.count := by
    ext s hs
    rw [Measure.map_apply hshift_meas hs, Measure.count_apply (hshift_meas hs),
      Measure.count_apply hs]
    have hpre : (fun i : Fin n ↦ i - 1) ⁻¹' s = (Equiv.addRight (1 : Fin n)) '' s := by
      ext i
      simp only [mem_preimage, mem_image, Equiv.coe_addRight]
      exact ⟨fun h ↦ ⟨i - 1, h, sub_add_cancel i 1⟩,
        fun ⟨j, hj, hji⟩ ↦ by rw [← hji, add_sub_cancel_right]; exact hj⟩
    rw [hpre, (Equiv.addRight (1 : Fin n)).injective.encard_image]
  have hmap :
      (uniformOn (Set.univ : Set (Fin n))).map (fun i : Fin n ↦ i - 1) =
        uniformOn (Set.univ : Set (Fin n)) := by
    rw [uniformOn_univ_eq_smul_count, Measure.map_smul _ hshift_meas.aemeasurable, hmap_count]
  refine ⟨(measurable_of_finite _).aemeasurable, (measurable_of_finite _).aemeasurable, ?_⟩
  have hcomp : cyclicPartialSumShift f = cyclicPartialSum f ∘ (fun i : Fin n ↦ i - 1) := rfl
  rw [hcomp, ← Measure.map_map (measurable_of_finite _) hshift_meas, hmap]

/-- Pointwise identity $X(i) - Y(i) = f(i)$ for the cyclic partial-sum construction on `Fin n`
whenever $\sum_{j=0}^{n-1} f(j) = 0$. -/
theorem cyclicPartialSum_sub_shift_eq {n : ℕ} [NeZero n] {f : Fin n → ℝ}
    (h_sum : ∑ j : Fin n, f j = 0) (i : Fin n) :
    cyclicPartialSum f i - cyclicPartialSumShift f i = f i := by
  rw [cyclicPartialSumShift_def, cyclicPartialSum_def, cyclicPartialSum_def]
  by_cases hi : i = 0
  · subst hi
    have hIic0 : Finset.Iic (0 : Fin n) = {0} := by
      ext j
      simp
    have hIic_sub : Finset.Iic ((0 : Fin n) - 1) = Finset.univ := by
      ext j
      simp only [Finset.mem_Iic, Finset.mem_univ, iff_true, Fin.le_def]
      by_cases hn1 : n = 1
      · subst hn1
        omega
      · have hn2 : 2 ≤ n := by
          have := NeZero.pos n
          omega
        have hsub : ((0 : Fin n) - 1).val = n - 1 := by
          rw [Fin.val_sub, Fin.val_one']
          simp [Nat.mod_eq_of_lt (by omega : 1 < n),
            Nat.mod_eq_of_lt (by omega : n - 1 < n)]
        have hj := j.isLt
        omega
    rw [hIic0, hIic_sub, Finset.sum_singleton, h_sum, sub_zero]
  · have hi_pos : 0 < i.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hi)
    have hsub_val : (i - 1).val = i.val - 1 := by
      rw [Fin.val_sub_one_of_ne_zero hi]
    have hIic_eq : Finset.Iic i = insert i (Finset.Iic (i - 1)) := by
      ext j
      simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.ext_iff, hsub_val]
      omega
    have hnotmem : i ∉ Finset.Iic (i - 1) := by
      simp only [Finset.mem_Iic, Fin.le_def, hsub_val]
      omega
    rw [hIic_eq, Finset.sum_insert hnotmem, add_sub_cancel_right]

/-- **Finite-uniform case (`arXiv:2607.05460v1`, line 69)**: on `(Fin n, uniformOn Set.univ)`,
every mean-zero risk $f : \mathrm{Fin}\, n \to \mathbb{R}$ admits identically distributed bounded
risks $X, Y \in \mathcal{L}^\infty \cap \mathcal{M}^\infty$ with $X(i) - Y(i) = f(i)$ pointwise
(and hence $P_{X - Y} = P_f$). -/
theorem exists_identDistrib_sub_eq_of_uniformOn_fin (n : ℕ) [NeZero n] {f : Fin n → ℝ}
    (h_zero : ∫ i, f i ∂uniformOn (Set.univ : Set (Fin n)) = 0) :
    ∃ (X Y : Fin n → ℝ),
      MemLp X ⊤ (uniformOn (Set.univ : Set (Fin n))) ∧
      MemLp Y ⊤ (uniformOn (Set.univ : Set (Fin n))) ∧
      HasAllMoments X (uniformOn (Set.univ : Set (Fin n))) ∧
      HasAllMoments Y (uniformOn (Set.univ : Set (Fin n))) ∧
      IdentDistrib X Y (uniformOn (Set.univ : Set (Fin n)))
        (uniformOn (Set.univ : Set (Fin n))) ∧
      (∀ i : Fin n, X i - Y i = f i) ∧
      (uniformOn (Set.univ : Set (Fin n))).map (fun i ↦ X i - Y i) =
        (uniformOn (Set.univ : Set (Fin n))).map f := by
  have hsum : ∑ i : Fin n, f i = 0 := by
    rw [integral_fintype Integrable.of_finite] at h_zero
    have hmass :
        ∀ i : Fin n, Measure.real (uniformOn (Set.univ : Set (Fin n))) {i} = (n : ℝ)⁻¹ :=
      fun i ↦ by
        rw [Measure.real, uniformOn_univ_eq_smul_count, smul_apply, Measure.count_singleton,
          Fintype.card_fin, smul_eq_mul, mul_one, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    simp_rw [hmass, smul_eq_mul, ← Finset.mul_sum, mul_eq_zero] at h_zero
    rcases h_zero with hinv | hsum
    · exfalso
      exact inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne n)) hinv
    · exact hsum
  refine ⟨cyclicPartialSum f, cyclicPartialSumShift f, ?_, ?_, ?_, ?_,
    identDistrib_cyclicPartialSum n f, cyclicPartialSum_sub_shift_eq hsum, ?_⟩
  · exact memLp_top_of_bound (measurable_of_finite _).aestronglyMeasurable
      (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖cyclicPartialSum f i‖))
      (Filter.Eventually.of_forall fun i ↦
        Finset.le_sup' (fun j ↦ ‖cyclicPartialSum f j‖) (Finset.mem_univ i))
  · exact memLp_top_of_bound (measurable_of_finite _).aestronglyMeasurable
      (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖cyclicPartialSumShift f i‖))
      (Filter.Eventually.of_forall fun i ↦
        Finset.le_sup' (fun j ↦ ‖cyclicPartialSumShift f j‖) (Finset.mem_univ i))
  · exact hasAllMoments_iff.mpr
      ⟨(measurable_of_finite _).aemeasurable, fun _ _ ↦ Integrable.of_finite⟩
  · exact hasAllMoments_iff.mpr
      ⟨(measurable_of_finite _).aemeasurable, fun _ _ ↦ Integrable.of_finite⟩
  · congr 1
    ext i
    exact cyclicPartialSum_sub_shift_eq hsum i

/-- **General finite-uniform case**: on any finite nonempty measurable space
`(S, uniformOn Set.univ)` with measurable singletons, every mean-zero risk admits identically
distributed risks in $\mathcal{L}^\infty \cap \mathcal{M}^\infty$ with $X - Y = f$ pointwise. -/
theorem exists_identDistrib_sub_eq_of_uniformOn_fintype {S : Type*} [Finite S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {f : S → ℝ}
    (h_zero : ∫ s, f s ∂uniformOn (Set.univ : Set S) = 0) :
    ∃ (X Y : S → ℝ),
      Measurable X ∧ Measurable Y ∧
      MemLp X ⊤ (uniformOn (Set.univ : Set S)) ∧
      MemLp Y ⊤ (uniformOn (Set.univ : Set S)) ∧
      HasAllMoments X (uniformOn (Set.univ : Set S)) ∧
      HasAllMoments Y (uniformOn (Set.univ : Set S)) ∧
      IdentDistrib X Y (uniformOn (Set.univ : Set S)) (uniformOn (Set.univ : Set S)) ∧
      (∀ s : S, X s - Y s = f s) ∧
      (uniformOn (Set.univ : Set S)).map (fun s ↦ X s - Y s) =
        (uniformOn (Set.univ : Set S)).map f := by
  let := Fintype.ofFinite S
  let n : ℕ := Fintype.card S
  have : NeZero n := ⟨Fintype.card_ne_zero⟩
  let e : S ≃ Fin n := Fintype.equivFin S
  have he_meas : Measurable e := fun _ _ ↦ (Set.toFinite _).measurableSet
  have he_symm_meas : Measurable e.symm := measurable_of_finite _
  have hmap_e :
      (uniformOn (Set.univ : Set S)).map e = uniformOn (Set.univ : Set (Fin n)) := by
    refine Measure.ext_of_singleton fun i ↦ ?_
    rw [Measure.map_apply he_meas (measurableSet_singleton i), uniformOn_univ_eq_smul_count,
      uniformOn_univ_eq_smul_count, smul_apply, smul_apply, Measure.count_singleton]
    have hpre : e ⁻¹' {i} = {e.symm i} := by
      ext s
      simp [e.eq_symm_apply]
    rw [hpre, Measure.count_singleton]
    simp [n]
  let g : Fin n → ℝ := f ∘ e.symm
  have hg_meas : Measurable g := measurable_of_finite _
  have hg_zero : ∫ i, g i ∂uniformOn (Set.univ : Set (Fin n)) = 0 := by
    rw [← hmap_e, integral_map he_meas.aemeasurable hg_meas.aestronglyMeasurable]
    simpa [g] using h_zero
  obtain ⟨X₀, Y₀, _, _, _, _, hXY₀_id, hsub₀, _⟩ :=
    exists_identDistrib_sub_eq_of_uniformOn_fin n hg_zero
  let X : S → ℝ := X₀ ∘ e
  let Y : S → ℝ := Y₀ ∘ e
  have hX_meas : Measurable X := (measurable_of_finite _).comp he_meas
  have hY_meas : Measurable Y := (measurable_of_finite _).comp he_meas
  have hXY_id : IdentDistrib X Y (uniformOn (Set.univ : Set S)) (uniformOn (Set.univ : Set S)) := by
    refine ⟨hX_meas.aemeasurable, hY_meas.aemeasurable, ?_⟩
    rw [show X = X₀ ∘ e from rfl, show Y = Y₀ ∘ e from rfl,
      ← Measure.map_map (measurable_of_finite _) he_meas,
      ← Measure.map_map (measurable_of_finite _) he_meas, hmap_e]
    exact hXY₀_id.map_eq
  have hX_lp : MemLp X ⊤ (uniformOn (Set.univ : Set S)) :=
    memLp_top_of_bound hX_meas.aestronglyMeasurable
      (Finset.univ.sup' Finset.univ_nonempty (fun s ↦ ‖X s‖))
      (Filter.Eventually.of_forall fun s ↦ Finset.le_sup' (fun t ↦ ‖X t‖) (Finset.mem_univ s))
  have hY_lp : MemLp Y ⊤ (uniformOn (Set.univ : Set S)) :=
    memLp_top_of_bound hY_meas.aestronglyMeasurable
      (Finset.univ.sup' Finset.univ_nonempty (fun s ↦ ‖Y s‖))
      (Filter.Eventually.of_forall fun s ↦ Finset.le_sup' (fun t ↦ ‖Y t‖) (Finset.mem_univ s))
  have hsub : ∀ s : S, X s - Y s = f s := fun s ↦ by
    simpa [X, Y, g] using hsub₀ (e s)
  refine ⟨X, Y, hX_meas, hY_meas, hX_lp, hY_lp,
    MemLp.hasAllMoments hX_lp, MemLp.hasAllMoments hY_lp, hXY_id, hsub, ?_⟩
  congr 1
  ext s
  exact hsub s

/-- **Equal-mass purely atomic realization**: on any probability space $(S, P)$ satisfying
`IsEqualMassAtomic P` (the infinite-state / abstract equal-mass generalization of finite-uniform
spaces), every integrable mean-zero risk $f : S \to \mathbb{R}$ admits measurable random variables
$X, Y \in \mathcal{L}^\infty(P) \cap \mathcal{M}^\infty(P)$ with $X \stackrel{d}{=} Y$,
$X - Y = f$ $P$-almost everywhere, and $P_{X - Y} = P_f$. -/
theorem exists_identDistrib_sub_eq_of_isEqualMassAtomic {S : Type*} [MeasurableSpace S]
    {P : Measure S} [IsProbabilityMeasure P] [IsEqualMassAtomic P]
    {f : S → ℝ} (hf_int : Integrable f P) (h_zero : ∫ ω, f ω ∂P = 0) :
    ∃ (X Y : S → ℝ),
      Measurable X ∧ Measurable Y ∧
      MemLp X ⊤ P ∧ MemLp Y ⊤ P ∧
      HasAllMoments X P ∧ HasAllMoments Y P ∧
      IdentDistrib X Y P P ∧
      (fun ω ↦ X ω - Y ω) =ᵐ[P] f ∧
      P.map (fun ω ↦ X ω - Y ω) = P.map f := by
  classical
  obtain ⟨n, a, A, hn1, ha_pos, ha_lt_top, hdisj, hA_atom, hA_mass, hcompl_null, hquant⟩ :=
    IsEqualMassAtomic.exists_fin_isAtom_partition P (IsProbabilityMeasure.ne_zero P)
  have : NeZero n := ⟨Nat.ne_zero_of_lt hn1⟩
  have hAm : ∀ i : Fin n, MeasurableSet (A i) := fun i ↦ (hA_atom i).1
  have hc_ex : ∀ i : Fin n, ∃ c : ℝ, f =ᵐ[P.restrict (A i)] fun _ ↦ c := fun i ↦
    exists_ae_eq_const_restrict_of_isAtom (hA_atom i) hf_int.aemeasurable
  choose c hc using hc_ex
  have ha_eq : a = (n : ℝ≥0∞)⁻¹ := by
    have huniv := hquant MeasurableSet.univ
    have hfilt : (Finset.univ.filter fun i : Fin n ↦ P (univ ∩ A i) = a) = Finset.univ := by
      ext i
      simp [hA_mass i]
    rw [measure_univ, hfilt, Finset.card_univ, Fintype.card_fin, mul_comm] at huniv
    exact ENNReal.eq_inv_of_mul_eq_one_left huniv.symm
  have hsum_c : ∑ i : Fin n, c i = 0 := by
    have hUnion_ae : (⋃ i : Fin n, A i : Set S) =ᵐ[P] univ := by
      rw [ae_eq_univ]
      simpa [Set.compl_eq_univ_sdiff] using hcompl_null
    have h_int_union : ∫ ω in ⋃ i : Fin n, A i, f ω ∂P = 0 := by
      rw [setIntegral_congr_set hUnion_ae, setIntegral_univ]
      exact h_zero
    rw [integral_iUnion hAm hdisj hf_int.integrableOn, tsum_fintype] at h_int_union
    have hterm : ∀ i : Fin n, ∫ ω in A i, f ω ∂P = a.toReal * c i := fun i ↦ by
      rw [integral_congr_ae (hc i), setIntegral_const, smul_eq_mul, Measure.real, hA_mass i]
    simp_rw [hterm, ← Finset.mul_sum, mul_eq_zero] at h_int_union
    rcases h_int_union with ha0 | hsum
    · exfalso
      exact (ENNReal.toReal_pos ha_pos.ne' ha_lt_top.ne).ne' ha0
    · exact hsum
  let idx : S → Fin n := fun ω ↦ if h : ∃ i : Fin n, ω ∈ A i then h.choose else 0
  have hidx_eq : ∀ {i : Fin n} {ω : S}, ω ∈ A i → idx ω = i := fun {i} {ω} hω ↦ by
    dsimp only [idx]
    split_ifs with h
    · by_contra hne
      exact (hdisj hne).le_bot ⟨h.choose_spec, hω⟩
    · exact False.elim (h ⟨i, hω⟩)
  have hidx_pre_ne : ∀ {j : Fin n}, j ≠ 0 → idx ⁻¹' {j} = A j := fun {j} hj0 ↦ by
    ext ω
    simp only [mem_preimage, mem_singleton_iff]
    constructor
    · intro hidx
      dsimp only [idx] at hidx
      split_ifs at hidx with hex
      · rw [← hidx]
        exact hex.choose_spec
      · exact False.elim (hj0 hidx.symm)
    · exact fun hω ↦ hidx_eq hω
  have hidx_pre_zero : idx ⁻¹' {0} = A 0 ∪ (univ \ ⋃ i : Fin n, A i) := by
    ext ω
    simp only [mem_preimage, mem_singleton_iff, mem_union, mem_sdiff, mem_univ, mem_iUnion,
      not_exists, true_and]
    constructor
    · intro hidx
      dsimp only [idx] at hidx
      split_ifs at hidx with hex
      · left
        rw [← hidx]
        exact hex.choose_spec
      · right
        exact not_exists.mp hex
    · rintro (hω | hno)
      · exact hidx_eq hω
      · dsimp only [idx]
        split_ifs with h
        · exact False.elim (hno h.choose h.choose_spec)
        · rfl
  have hidx_pre_sing : ∀ j : Fin n, MeasurableSet (idx ⁻¹' {j}) := fun j ↦ by
    by_cases hj : j = 0
    · subst hj
      rw [hidx_pre_zero]
      exact (hAm 0).union (MeasurableSet.univ.diff (MeasurableSet.iUnion hAm))
    · rw [hidx_pre_ne hj]
      exact hAm j
  have hidx_meas : Measurable idx := fun s _ ↦ by
    have hpre : idx ⁻¹' s = ⋃ j ∈ s.toFinite.toFinset, idx ⁻¹' {j} := by
      ext ω
      simp
    rw [hpre]
    exact Finset.measurableSet_biUnion _ fun j _ ↦ hidx_pre_sing j
  have hmap_idx : P.map idx = uniformOn (Set.univ : Set (Fin n)) := by
    refine Measure.ext_of_singleton fun j ↦ ?_
    rw [Measure.map_apply hidx_meas (measurableSet_singleton j), uniformOn_univ_eq_smul_count,
      smul_apply, Measure.count_singleton, Fintype.card_fin, smul_eq_mul, mul_one, ← ha_eq]
    by_cases hj : j = 0
    · subst hj
      rw [hidx_pre_zero]
      refine le_antisymm ?_ ?_
      · calc P (A 0 ∪ (univ \ ⋃ i : Fin n, A i))
            ≤ P (A 0) + P (univ \ ⋃ i : Fin n, A i) := measure_union_le _ _
          _ = a + 0 := by rw [hA_mass 0, hcompl_null]
          _ = a := add_zero a
      · exact (hA_mass 0).symm.trans_le (measure_mono subset_union_left)
    · rw [hidx_pre_ne hj, hA_mass j]
  let X : S → ℝ := cyclicPartialSum c ∘ idx
  let Y : S → ℝ := cyclicPartialSumShift c ∘ idx
  have hX_meas : Measurable X := (measurable_of_finite _).comp hidx_meas
  have hY_meas : Measurable Y := (measurable_of_finite _).comp hidx_meas
  have hXY_id : IdentDistrib X Y P P := by
    refine ⟨hX_meas.aemeasurable, hY_meas.aemeasurable, ?_⟩
    rw [show X = cyclicPartialSum c ∘ idx from rfl,
      show Y = cyclicPartialSumShift c ∘ idx from rfl,
      ← Measure.map_map (measurable_of_finite _) hidx_meas,
      ← Measure.map_map (measurable_of_finite _) hidx_meas, hmap_idx]
    exact (identDistrib_cyclicPartialSum n c).map_eq
  have hX_lp : MemLp X ⊤ P :=
    memLp_top_of_bound hX_meas.aestronglyMeasurable
      (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖cyclicPartialSum c i‖))
      (Filter.Eventually.of_forall fun ω ↦
        Finset.le_sup' (fun i ↦ ‖cyclicPartialSum c i‖) (Finset.mem_univ (idx ω)))
  have hY_lp : MemLp Y ⊤ P :=
    memLp_top_of_bound hY_meas.aestronglyMeasurable
      (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖cyclicPartialSumShift c i‖))
      (Filter.Eventually.of_forall fun ω ↦
        Finset.le_sup' (fun i ↦ ‖cyclicPartialSumShift c i‖) (Finset.mem_univ (idx ω)))
  have hae_mem : ∀ᵐ ω ∂P, ∃ i : Fin n, ω ∈ A i := by
    rw [ae_iff]
    have hset : {ω : S | ¬ ∃ i : Fin n, ω ∈ A i} = univ \ ⋃ i : Fin n, A i := by
      ext ω
      simp
    rw [hset]
    exact hcompl_null
  have hae_all : ∀ᵐ ω ∂P, ∀ i : Fin n, ω ∈ A i → f ω = c i := by
    rw [ae_all_iff]
    intro i
    exact (ae_restrict_iff' (hAm i)).mp (hc i)
  have hae_sub : (fun ω ↦ X ω - Y ω) =ᵐ[P] f := by
    filter_upwards [hae_mem, hae_all] with ω ⟨i, hi⟩ hall
    have hid : idx ω = i := hidx_eq hi
    calc X ω - Y ω
        = cyclicPartialSum c i - cyclicPartialSumShift c i := by simp [X, Y, hid]
      _ = c i := cyclicPartialSum_sub_shift_eq hsum_c i
      _ = f ω := (hall i hi).symm
  exact ⟨X, Y, hX_meas, hY_meas, hX_lp, hY_lp,
    MemLp.hasAllMoments hX_lp, MemLp.hasAllMoments hY_lp,
    hXY_id, hae_sub, Measure.map_congr hae_sub⟩

/-! ### 4. Combined Maintained Adequacy Theorem (`IsAtomless P ∨ IsEqualMassAtomic P`) -/

/-- **Maintained adequacy theorem (`arXiv:2607.05460v1`, line 69)**: on any probability space
$(S, P)$ satisfying the maintained adequacy assumption of Maccheroni, Marinacci, Wang, and Wu
(2025) — namely, $P$ is either atomless (`IsAtomless P`) or equal-mass purely atomic
(`IsEqualMassAtomic P`) — every integrable mean-zero risk $f : S \to \mathbb{R}$ admits
measurable $X, Y : S \to \mathbb{R}$ with $X \stackrel{d}{=} Y$ and $P_{X - Y} = P_f$. -/
theorem exists_identDistrib_sub_eq_law_of_adequate {S : Type*} [MeasurableSpace S]
    {P : Measure S} [IsProbabilityMeasure P] (hP : IsAtomless P ∨ IsEqualMassAtomic P)
    {f : S → ℝ} (hf_int : Integrable f P) (h_zero : ∫ ω, f ω ∂P = 0) :
    ∃ (X Y : S → ℝ),
      Measurable X ∧ Measurable Y ∧
      IdentDistrib X Y P P ∧
      P.map (fun ω ↦ X ω - Y ω) = P.map f := by
  rcases hP with h_atomless | h_atomic
  · obtain ⟨X, Y, hX_meas, hY_meas, _, hXY_id, hsub_law⟩ :=
      exists_identDistrib_sub_eq_law_of_isAtomless hf_int h_zero
    exact ⟨X, Y, hX_meas, hY_meas, hXY_id, hsub_law⟩
  · obtain ⟨X, Y, hX_meas, hY_meas, _, _, _, _, hXY_id, _, hsub_law⟩ :=
      exists_identDistrib_sub_eq_of_isEqualMassAtomic hf_int h_zero
    exact ⟨X, Y, hX_meas, hY_meas, hXY_id, hsub_law⟩

/-- **Maintained adequacy $\mathcal{L}^\infty$ theorem (`arXiv:2607.05460v1`, Footnote 1 and
line 69)**: under `IsAtomless P ∨ IsEqualMassAtomic P`, any mean-zero $f \in \mathcal{L}^\infty(P)$
is realized in law as $X - Y$ with $X, Y \in \mathcal{L}^\infty(P)$ and $X \stackrel{d}{=} Y$. -/
theorem exists_identDistrib_sub_eq_law_memLp_top_of_adequate {S : Type*} [MeasurableSpace S]
    {P : Measure S} [IsProbabilityMeasure P] (hP : IsAtomless P ∨ IsEqualMassAtomic P)
    {f : S → ℝ} (hf : MemLp f ⊤ P) (h_zero : ∫ ω, f ω ∂P = 0) :
    ∃ (X Y : S → ℝ),
      Measurable X ∧ Measurable Y ∧
      MemLp X ⊤ P ∧ MemLp Y ⊤ P ∧
      IdentDistrib X Y P P ∧
      P.map (fun ω ↦ X ω - Y ω) = P.map f := by
  rcases hP with h_atomless | h_atomic
  · exact exists_identDistrib_sub_eq_law_memLp_top_of_isAtomless hf h_zero
  · obtain ⟨X, Y, hX_meas, hY_meas, hX_lp, hY_lp, _, _, hXY_id, _, hsub_law⟩ :=
      exists_identDistrib_sub_eq_of_isEqualMassAtomic (hf.integrable le_top) h_zero
    exact ⟨X, Y, hX_meas, hY_meas, hX_lp, hY_lp, hXY_id, hsub_law⟩

/-- **Maintained adequacy $\mathcal{M}^\infty$ theorem (`arXiv:2607.05460v1`, Footnote 1 and
line 69)**: under `IsAtomless P ∨ IsEqualMassAtomic P`, any mean-zero $f \in \mathcal{M}^\infty(P)$
is realized in law as $X - Y$ with $X, Y \in \mathcal{M}^\infty(P)$ and $X \stackrel{d}{=} Y$. -/
theorem exists_identDistrib_sub_eq_law_hasAllMoments_of_adequate {S : Type*} [MeasurableSpace S]
    {P : Measure S} [IsProbabilityMeasure P] (hP : IsAtomless P ∨ IsEqualMassAtomic P)
    {f : S → ℝ} (hf : HasAllMoments f P) (h_zero : ∫ ω, f ω ∂P = 0) :
    ∃ (X Y : S → ℝ),
      Measurable X ∧ Measurable Y ∧
      HasAllMoments X P ∧ HasAllMoments Y P ∧
      IdentDistrib X Y P P ∧
      P.map (fun ω ↦ X ω - Y ω) = P.map f := by
  rcases hP with h_atomless | h_atomic
  · exact exists_identDistrib_sub_eq_law_hasAllMoments_of_isAtomless hf h_zero
  · obtain ⟨X, Y, hX_meas, hY_meas, _, _, hX_m, hY_m, hXY_id, _, hsub_law⟩ :=
      exists_identDistrib_sub_eq_of_isEqualMassAtomic hf.integrable h_zero
    exact ⟨X, Y, hX_meas, hY_meas, hX_m, hY_m, hXY_id, hsub_law⟩

/-! ### 5. Non-Vacuity Benchmarks -/

/-- Non-vacuity witness on the atomless probability space $([0, 1], \mathrm{Leb})$: the
non-constant centered risk $f(u) = u - 1/2$ satisfies `IsAtomless`, `MemLp f ⊤`, `HasAllMoments`,
mean zero, and strict positivity $0 < a$ of the coupling normalization constant. -/
theorem nonvacuity_unitInterval_centered :
    let f : I → ℝ := fun u ↦ (u : ℝ) - 1 / 2
    IsAtomless (volume : Measure I) ∧
      Integrable f (volume : Measure I) ∧
      MemLp f ⊤ (volume : Measure I) ∧
      HasAllMoments f (volume : Measure I) ∧
      (∫ u : I, f u ∂(volume : Measure I) = 0) ∧
      0 < posFirstMoment ((volume : Measure I).map f) ∧
      ∃ (X Y : I → ℝ),
        Measurable X ∧ Measurable Y ∧
        MemLp X ⊤ (volume : Measure I) ∧ MemLp Y ⊤ (volume : Measure I) ∧
        HasAllMoments X (volume : Measure I) ∧ HasAllMoments Y (volume : Measure I) ∧
        IdentDistrib X Y (volume : Measure I) (volume : Measure I) ∧
        (volume : Measure I).map (fun u ↦ X u - Y u) = (volume : Measure I).map f := by
  intro f
  have : IsAtomless (volume : Measure I) :=
    isAtomless_iff_nullSingletonClass.mpr
      ⟨fun u ↦ by rw [← Icc_self u, unitInterval.volume_Icc, sub_self, ENNReal.ofReal_zero]⟩
  have hf_cont : Continuous f := continuous_subtype_val.sub continuous_const
  have hf_bound : ∀ u : I, ‖f u‖ ≤ 1 := fun u ↦ by
    rw [Real.norm_eq_abs, abs_le]
    have hu0 : (0 : ℝ) ≤ u := u.2.1
    have hu1 : (u : ℝ) ≤ 1 := u.2.2
    simp only [f]
    constructor <;> linarith
  have hf_lp : MemLp f ⊤ (volume : Measure I) :=
    memLp_top_of_bound hf_cont.aestronglyMeasurable 1 (Filter.Eventually.of_forall hf_bound)
  have hf_m : HasAllMoments f (volume : Measure I) := MemLp.hasAllMoments hf_lp
  have hf_int : Integrable f (volume : Measure I) := hf_lp.integrable le_top
  have hzero : ∫ u : I, f u ∂(volume : Measure I) = 0 := by
    rw [unitInterval.volume_def,
      MeasureTheory.integral_subtype_comap measurableSet_Icc (fun x : ℝ ↦ x - 1 / 2),
      MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one]
    have hid_int : IntervalIntegrable (fun x : ℝ ↦ x) volume 0 1 :=
      continuous_id.intervalIntegrable 0 1
    rw [intervalIntegral.integral_sub hid_int (continuous_const.intervalIntegrable 0 1)]
    norm_num
  have ha_pos : 0 < posFirstMoment ((volume : Measure I).map f) := by
    have hμ_int : Integrable id ((volume : Measure I).map f) :=
      (integrable_map_measure aestronglyMeasurable_id hf_int.aemeasurable).mpr hf_int
    have h_pos_nonneg : 0 ≤ᵐ[posPartMeasure ((volume : Measure I).map f)] (id : ℝ → ℝ) :=
      (ae_pos_posPartMeasure _).mono fun _ hx ↦ hx.le
    refine lt_of_le_of_ne (posFirstMoment_nonneg _) ?_
    intro ha0
    rw [posFirstMoment_def] at ha0
    have hae : (fun z : ℝ ↦ z) =ᵐ[posPartMeasure ((volume : Measure I).map f)] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae h_pos_nonneg (integrable_id_posPartMeasure hμ_int)).mp
        ha0.symm
    have hnull_pos : ((volume : Measure I).map f) (Ioi 0) = 0 := by
      have hsub : Ioi (0 : ℝ) ⊆ {z : ℝ | z ≠ 0} := fun z hz ↦ ne_of_gt hz
      have hzero_set : posPartMeasure ((volume : Measure I).map f) {z : ℝ | z ≠ 0} = 0 := by
        rw [Filter.EventuallyEq, ae_iff] at hae
        exact hae
      have heq := measure_mono_null hsub hzero_set
      rwa [posPartMeasure_apply _ measurableSet_Ioi, inter_self] at heq
    let a : I := ⟨3 / 4, by norm_num⟩
    have hpre_sub : (Icc a 1 : Set I) ⊆ f ⁻¹' Ioi 0 := fun u hu ↦ by
      have hu1 : (3 / 4 : ℝ) ≤ u := hu.1
      simp only [mem_preimage, mem_Ioi, f]
      linarith
    have hIcc_pos : (0 : ℝ≥0∞) < volume (Icc a 1) := by
      rw [unitInterval.volume_Icc]
      change 0 < ENNReal.ofReal ((1 : ℝ) - 3 / 4)
      norm_num
    have hle : volume (Icc a 1) ≤ ((volume : Measure I).map f) (Ioi 0) := by
      rw [Measure.map_apply hf_cont.measurable measurableSet_Ioi]
      exact measure_mono hpre_sub
    exact hIcc_pos.ne' (le_antisymm (hle.trans_eq hnull_pos) zero_le)
  obtain ⟨X, Y, hX, hY, hXY_law, hId, hsub⟩ :=
    exists_identDistrib_sub_eq_law_of_isAtomless hf_int hzero
  obtain ⟨hX_lp, hY_lp⟩ :=
    memLp_top_of_map_eq_couplingMeasure hf_lp hzero hX.aemeasurable hY.aemeasurable hXY_law
  obtain ⟨hX_m, hY_m⟩ :=
    hasAllMoments_of_map_eq_couplingMeasure hf_m hzero hX.aemeasurable hY.aemeasurable hXY_law
  exact ⟨inferInstance, hf_int, hf_lp, hf_m, hzero, ha_pos,
    X, Y, hX, hY, hX_lp, hY_lp, hX_m, hY_m, hId, hsub⟩

/-- Non-vacuity witness on the finite-uniform space `(Fin 3, uniformOn Set.univ)` with non-zero
centered risk `f = ![-1, 0, 1]`. -/
theorem nonvacuity_fin_three_uniform :
    let P : Measure (Fin 3) := uniformOn (Set.univ : Set (Fin 3))
    let f : Fin 3 → ℝ := ![-1, 0, 1]
    IsEqualMassAtomic P ∧
      (∫ i, f i ∂P = 0) ∧
      0 < posFirstMoment (P.map f) ∧
      ∃ (X Y : Fin 3 → ℝ),
        MemLp X ⊤ P ∧ MemLp Y ⊤ P ∧
        HasAllMoments X P ∧ HasAllMoments Y P ∧
        IdentDistrib X Y P P ∧
        (∀ i : Fin 3, X i - Y i = f i) ∧
        P.map (fun i ↦ X i - Y i) = P.map f := by
  intro P f
  have hP_atomic : IsEqualMassAtomic P := isEqualMassAtomic_uniformOn_univ
  have hmass : ∀ i : Fin 3, P.real {i} = (3 : ℝ)⁻¹ := fun i ↦ by
    dsimp only [P]
    rw [Measure.real, uniformOn_univ_eq_smul_count, smul_apply, Measure.count_singleton,
      Fintype.card_fin, smul_eq_mul, mul_one, ENNReal.toReal_inv]
    norm_num
  have hzero : ∫ i, f i ∂P = 0 := by
    rw [integral_fintype Integrable.of_finite]
    simp_rw [hmass, smul_eq_mul, Fin.sum_univ_three]
    norm_num [f]
  have ha_pos : 0 < posFirstMoment (P.map f) := by
    have hP_sub :
        (posPartMeasure (P.map f)).real {1} * (1 : ℝ) ≤ posFirstMoment (P.map f) := by
      rw [posFirstMoment_def]
      have hnn : 0 ≤ᵐ[posPartMeasure (P.map f)] fun x : ℝ ↦ x :=
        (ae_pos_posPartMeasure _).mono fun _ hx ↦ hx.le
      calc (posPartMeasure (P.map f)).real {1} * (1 : ℝ)
          = ∫ x in ({1} : Set ℝ), x ∂posPartMeasure (P.map f) := by
              have h_ae :
                  (fun x : ℝ ↦ x) =ᵐ[(posPartMeasure (P.map f)).restrict ({1} : Set ℝ)]
                    fun _ ↦ (1 : ℝ) := by
                rw [Filter.EventuallyEq, ae_restrict_iff' (measurableSet_singleton 1)]
                exact Filter.Eventually.of_forall fun x hx ↦ hx
              rw [integral_congr_ae h_ae, setIntegral_const, smul_eq_mul]
        _ ≤ ∫ x, x ∂posPartMeasure (P.map f) := by
              have hmap_int : Integrable id (P.map f) :=
                (integrable_map_measure aestronglyMeasurable_id
                  (measurable_of_finite _).aemeasurable).mpr Integrable.of_finite
              exact setIntegral_le_integral (integrable_id_posPartMeasure hmap_int) hnn
    have h_atom : 0 < (posPartMeasure (P.map f)).real {1} := by
      rw [Measure.real, posPartMeasure_apply _ (measurableSet_singleton 1)]
      have h1_mem : ({1} : Set ℝ) ∩ Ioi 0 = {1} := by
        ext x
        simp only [mem_inter_iff, mem_singleton_iff, mem_Ioi, and_iff_left_iff_imp]
        rintro rfl
        norm_num
      rw [h1_mem, Measure.map_apply (measurable_of_finite _) (measurableSet_singleton 1)]
      have hpre : (2 : Fin 3) ∈ f ⁻¹' {1} := by simp [f]
      have hle : P {2} ≤ P (f ⁻¹' {1}) := measure_mono (singleton_subset_iff.mpr hpre)
      have hP2 : P {2} = (3 : ℝ≥0∞)⁻¹ := by
        dsimp only [P]
        rw [uniformOn_univ_eq_smul_count, smul_apply, Measure.count_singleton, Fintype.card_fin,
          smul_eq_mul, mul_one]
        norm_num
      have hlt : (0 : ℝ≥0∞) < P (f ⁻¹' {1}) :=
        (by rw [hP2]; norm_num : (0 : ℝ≥0∞) < P {2}).trans_le hle
      exact ENNReal.toReal_pos hlt.ne' (measure_ne_top P _)
    linarith
  obtain ⟨X, Y, hX_lp, hY_lp, hX_m, hY_m, hId, hsub, hmap⟩ :=
    exists_identDistrib_sub_eq_of_uniformOn_fin 3 hzero
  exact ⟨hP_atomic, hzero, ha_pos, X, Y, hX_lp, hY_lp, hX_m, hY_m, hId, hsub, hmap⟩

end Papers.arxiv_2607_05460
