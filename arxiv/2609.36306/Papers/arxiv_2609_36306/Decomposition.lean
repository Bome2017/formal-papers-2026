module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Preiss, "A note on Rainwater's
   Theorem", arXiv:2609.36306, https://arxiv.org/abs/2609.36306v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_36306.Separation

import Mathlib.Data.Nat.Pairing
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.ProductMeasure

/-!
# Glicksberg–König–Seever Decomposition for Analytic Sets of Signed Baire Measures

Formalizes Theorem `T-4` (`thm_T_4`) and its $Z_\sigma$ refinement (`thm_T_4_zSigma`) from David
Preiss's note *"A note on Rainwater's Theorem"* (`arXiv:2609.36306`, lines 394–455 and 475–478),
under standard Lean axioms:

- Given a nonempty analytic subset $N \subseteq \mathcal{M}_s(X)$ satisfying condition $(\star)$
  (`SatisfiesStar N`) and any signed Baire measure $\mu \in \mathcal{M}_s(X)$, there exist a Baire
  measurable function $g : X \to \mathbb{R}$, a Baire (respectively $Z_\sigma$) set
  $B \subseteq X$, and a Baire probability measure $\xi \in \mathcal{P}(N)$ with finite expected
  total-variation norm $\int_N \|\nu\|\, d\xi(\nu) < \infty$ and barycenter $\hat\lambda$ such that
  $g = 0$ on $B$, $\int_X |g|\, d|\hat\lambda| < \infty$, $|\nu|(B) = 0$ for all $\nu \in N$, and
  $$\mu(E) = \mu(E \cap B) + \int_{E \setminus B} g(x)\, d\hat\lambda(x)$$
  for every Baire set $E \subseteq X$.

## Main declarations

- `thm_T_4`: Glicksberg–König–Seever decomposition for nonempty analytic subsets
  $N \subseteq \mathcal{M}_s(X)$ satisfying `SatisfiesStar N`.
- `thm_T_4_zSigma`: $Z_\sigma$ refinement of `thm_T_4` replacing the singular Baire carrier $B$ by
  a $Z_\sigma$ subset.

## Source correspondence

- `Remark_on_Rainwaters_Theorem.tex:396-455` (`\label{T-4}`, equation `\eqref{E}`): `thm_T_4`.
- `Remark_on_Rainwaters_Theorem.tex:475-478` (Remark on $Z_\sigma$ sets): `thm_T_4_zSigma`.

## Formalization Notes

Theorem `T-4` requires $N$ to be nonempty (`hN_ne : N.Nonempty`), since $\mathcal{P}(\emptyset) =
\emptyset$ while $N = \emptyset$ satisfies both analyticity and $(\star)$; see
`README.md#formalization-notes` and `thm_T_4_not_of_empty`.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal BoundedContinuousFunction Topology

namespace Papers.arxiv_2609_36306

section GeneralDecomposition

variable {X : Type*} [TopologicalSpace X]

/-! ### 1. Measurability of total variation on `SatisfiesStar` sets and Jordan helpers -/

private noncomputable def supEvalSeq {N : Set (WeakSignedMeasure X)} (h_seq : ℕ → X →ᵇ ℝ) :
    ℕ → C(N, ℝ)
  | 0 => ⟨fun ν ↦ evalBCF ν.1 (h_seq 0), (continuous_evalBCF _).comp continuous_subtype_val⟩
  | k + 1 =>
    ⟨fun ν ↦ max (supEvalSeq h_seq k ν) (evalBCF ν.1 (h_seq (k + 1))),
      (supEvalSeq h_seq k).continuous.max ((continuous_evalBCF _).comp continuous_subtype_val)⟩

private lemma le_supEvalSeq {N : Set (WeakSignedMeasure X)} (h_seq : ℕ → X →ᵇ ℝ)
    (ν : N) {n k : ℕ} (hnk : n ≤ k) :
    evalBCF ν.1 (h_seq n) ≤ supEvalSeq h_seq k ν := by
  induction k with
  | zero =>
    obtain rfl := Nat.le_zero.mp hnk
    exact le_rfl
  | succ k ih =>
    rcases Nat.of_le_succ hnk with hle | rfl
    · exact (ih hle).trans (le_max_left _ _)
    · exact le_max_right _ _

private lemma supEvalSeq_le_of_forall {N : Set (WeakSignedMeasure X)} (h_seq : ℕ → X →ᵇ ℝ)
    (ν : N) {u : ℝ} (hu : ∀ n, evalBCF ν.1 (h_seq n) ≤ u) (k : ℕ) :
    supEvalSeq h_seq k ν ≤ u := by
  induction k with
  | zero => exact hu 0
  | succ k ih => exact max_le ih (hu (k + 1))

/-- Under `SatisfiesStar N`, the total-variation norm $\nu \mapsto \|\nu\|$ is Baire measurable on
the subtype $N$. -/
private lemma measurable_baire_radonNorm_of_satisfiesStar {N : Set (WeakSignedMeasure X)}
    (hN_ne : N.Nonempty) (hN_star : SatisfiesStar N) :
    Measurable[TauCeti.baire N]
      (fun ν : N ↦ @SignedMeasure.radonNorm X (TauCeti.baire X) (toSignedMeasureEquiv X ν.1)) := by
  obtain ⟨H, hH_cnt, -, hH_lub⟩ := satisfiesStar_iff.mp hN_star
  obtain ⟨ν₀, hν₀⟩ := hN_ne
  obtain ⟨_, ⟨h₀, hh₀, rfl⟩, -⟩ :=
    (lt_isLUB_iff (hH_lub ν₀ hν₀)).mp (sub_lt_self _ zero_lt_one)
  obtain ⟨h_seq, rfl⟩ := hH_cnt.exists_eq_range ⟨h₀, hh₀⟩
  refine @measurable_of_tendsto_metrizable N ℝ (TauCeti.baire N) _ _ _ _
    (fun k ν ↦ supEvalSeq h_seq k ν) _
    (fun k ↦ (supEvalSeq h_seq k).measurable_baire)
    (tendsto_pi_nhds.mpr fun ν ↦ ?_)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlub := hH_lub ν.1 ν.2
  obtain ⟨_, ⟨_, ⟨K, rfl⟩, rfl⟩, hgt⟩ := (lt_isLUB_iff hlub).mp (sub_lt_self _ hε)
  refine ⟨K, fun k hk ↦ ?_⟩
  have hlo : evalBCF ν.1 (h_seq K) ≤ supEvalSeq h_seq k ν := le_supEvalSeq h_seq ν hk
  have hhi : supEvalSeq h_seq k ν ≤
      @SignedMeasure.radonNorm X (TauCeti.baire X) (toSignedMeasureEquiv X ν.1) :=
    supEvalSeq_le_of_forall h_seq ν (fun n ↦ hlub.1 ⟨h_seq n, ⟨n, rfl⟩, rfl⟩) k
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma toJordanDecomposition_restrict {α : Type*} [MeasurableSpace α]
    (σ : SignedMeasure α) {M : Set α} (hM : MeasurableSet M) :
    SignedMeasure.toJordanDecomposition (σ.restrict M) =
      ⟨σ.toJordanDecomposition.posPart.restrict M,
        σ.toJordanDecomposition.negPart.restrict M,
        ((σ.toJordanDecomposition.mutuallySingular.restrict M).symm.restrict M).symm⟩ := by
  refine SignedMeasure.toJordanDecomposition_eq ?_
  ext A hA
  simp only [JordanDecomposition.toSignedMeasure, sub_apply,
    Measure.toSignedMeasure_apply_measurable hA, measureReal_restrict_apply hA,
    VectorMeasure.restrict_apply σ hM hA]
  exact σ.apply_eq_posPart_real_sub_negPart_real (hA.inter hM)

private lemma totalVariation_restrict {α : Type*} [MeasurableSpace α]
    (σ : SignedMeasure α) {M : Set α} (hM : MeasurableSet M) :
    SignedMeasure.totalVariation (σ.restrict M) = σ.totalVariation.restrict M := by
  rw [SignedMeasure.totalVariation, toJordanDecomposition_restrict σ hM,
    SignedMeasure.totalVariation, Measure.restrict_add]

private lemma nonnegToMeasure_ofFiniteBaireMeasure {Y : Type*} [TopologicalSpace Y]
    (ρ : @Measure Y (TauCeti.baire Y)) [hρ : @IsFiniteMeasure Y (TauCeti.baire Y) ρ] :
    nonnegToMeasure (ofFiniteBaireMeasure_mem_nonnegMeasures ρ) = ρ := by
  let _ : MeasurableSpace Y := TauCeti.baire Y
  have hjd : (@Measure.toSignedMeasure Y (TauCeti.baire Y) ρ hρ).toJordanDecomposition =
      ⟨ρ, 0, Measure.MutuallySingular.zero_right⟩ :=
    SignedMeasure.toJordanDecomposition_eq (by simp [JordanDecomposition.toSignedMeasure])
  simp [nonnegToMeasure_def, ofFiniteBaireMeasure_def, hjd]

/-- Hahn sign function $s_\sigma : \alpha \to \{\pm 1\}$ satisfying $|s_\sigma| = 1$,
$s_\sigma^2 = 1$, and $\sigma = |\sigma|.\mathrm{withDensity}_v\, s_\sigma$. -/
private noncomputable def hahnSign {α : Type*} [MeasurableSpace α] (σ : SignedMeasure α) :
    α → ℝ :=
  let P := Classical.choose σ.toJordanDecomposition_spec
  P.indicator (fun _ ↦ (1 : ℝ)) - Pᶜ.indicator (fun _ ↦ (1 : ℝ))

private lemma hahnSign_spec {α : Type*} [MeasurableSpace α] (σ : SignedMeasure α) :
    Measurable (hahnSign σ) ∧
      (∀ x, |hahnSign σ x| = 1) ∧
      (∀ x, hahnSign σ x * hahnSign σ x = 1) ∧
      (∃ P : Set α, MeasurableSet P ∧
        (∀ E ⊆ P, MeasurableSet E → σ E = σ.totalVariation.real E) ∧
        (∀ E ⊆ Pᶜ, MeasurableSet E → σ E = -σ.totalVariation.real E)) ∧
      σ.totalVariation.withDensityᵥ (hahnSign σ) = σ := by
  let P := Classical.choose σ.toJordanDecomposition_spec
  obtain ⟨hP_meas, hP_pos, hP_neg, hpos_eq, hneg_eq⟩ :=
    Classical.choose_spec σ.toJordanDecomposition_spec
  have hs_meas : Measurable (hahnSign σ) :=
    ((measurable_const.indicator hP_meas).sub (measurable_const.indicator hP_meas.compl))
  have hs_val : ∀ x, (x ∈ P → hahnSign σ x = 1) ∧ (x ∉ P → hahnSign σ x = -1) := fun x ↦ by
    constructor <;> intro hx
    · have hxc : x ∉ Pᶜ := fun h ↦ h hx
      change P.indicator (fun _ ↦ (1 : ℝ)) x - Pᶜ.indicator (fun _ ↦ (1 : ℝ)) x = 1
      rw [indicator_of_mem hx, indicator_of_notMem hxc, sub_zero]
    · have hxc : x ∈ Pᶜ := hx
      change P.indicator (fun _ ↦ (1 : ℝ)) x - Pᶜ.indicator (fun _ ↦ (1 : ℝ)) x = -1
      rw [indicator_of_notMem hx, indicator_of_mem hxc, zero_sub]
  have hs_abs : ∀ x, |hahnSign σ x| = 1 := fun x ↦ by
    by_cases hx : x ∈ P
    · simp [(hs_val x).1 hx]
    · simp [(hs_val x).2 hx]
  have hs_sq : ∀ x, hahnSign σ x * hahnSign σ x = 1 := fun x ↦ by
    by_cases hx : x ∈ P
    · simp [(hs_val x).1 hx]
    · simp [(hs_val x).2 hx]
  have hpos_compl : σ.toJordanDecomposition.posPart Pᶜ = 0 := by
    rw [hpos_eq, SignedMeasure.toMeasureOfZeroLE_apply _ hP_pos hP_meas hP_meas.compl]
    simp
  have hneg_P : σ.toJordanDecomposition.negPart P = 0 := by
    rw [hneg_eq, SignedMeasure.toMeasureOfLEZero_apply _ hP_neg hP_meas.compl hP_meas]
    simp
  have hE_P : ∀ E ⊆ P, MeasurableSet E → σ E = σ.totalVariation.real E := fun E hEP hEm ↦ by
    have hn0 : σ.toJordanDecomposition.negPart.real E = 0 := by
      simp [measureReal_def, measure_mono_null hEP hneg_P]
    rw [σ.apply_eq_posPart_real_sub_negPart_real hEm, SignedMeasure.totalVariation,
      measureReal_add_apply, hn0, sub_zero, add_zero]
  have hE_Pc : ∀ E ⊆ Pᶜ, MeasurableSet E → σ E = -σ.totalVariation.real E := fun E hEPc hEm ↦ by
    have hp0 : σ.toJordanDecomposition.posPart.real E = 0 := by
      simp [measureReal_def, measure_mono_null hEPc hpos_compl]
    rw [σ.apply_eq_posPart_real_sub_negPart_real hEm, SignedMeasure.totalVariation,
      measureReal_add_apply, hp0, zero_sub, zero_add]
  refine ⟨hs_meas, hs_abs, hs_sq, ⟨P, hP_meas, hE_P, hE_Pc⟩, ?_⟩
  have hint : Integrable (hahnSign σ) σ.totalVariation :=
    Integrable.of_bound hs_meas.aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by simp [Real.norm_eq_abs, hs_abs x])
  ext E hE
  rw [withDensityᵥ_apply hint hE]
  have hsplit : E = (E ∩ P) ∪ (E ∩ Pᶜ) := (inter_union_compl E P).symm
  have hdisj : Disjoint (E ∩ P) (E ∩ Pᶜ) := disjoint_compl_right.mono inf_le_right inf_le_right
  rw [hsplit, setIntegral_union hdisj (hE.inter hP_meas.compl) hint.integrableOn hint.integrableOn,
    VectorMeasure.of_union hdisj (hE.inter hP_meas) (hE.inter hP_meas.compl),
    hE_P (E ∩ P) inter_subset_right (hE.inter hP_meas),
    hE_Pc (E ∩ Pᶜ) inter_subset_right (hE.inter hP_meas.compl)]
  have h1 : (∫ x in E ∩ P, hahnSign σ x ∂σ.totalVariation) = σ.totalVariation.real (E ∩ P) := by
    have hcongr : EqOn (hahnSign σ) (fun _ ↦ (1 : ℝ)) (E ∩ P) :=
      fun x hx ↦ (hs_val x).1 hx.2
    rw [setIntegral_congr_fun (hE.inter hP_meas) hcongr, setIntegral_const, smul_eq_mul, mul_one]
  have h2 : (∫ x in E ∩ Pᶜ, hahnSign σ x ∂σ.totalVariation) =
      -σ.totalVariation.real (E ∩ Pᶜ) := by
    have hcongr : EqOn (hahnSign σ) (fun _ ↦ (-1 : ℝ)) (E ∩ Pᶜ) :=
      fun x hx ↦ (hs_val x).2 hx.2
    rw [setIntegral_congr_fun (hE.inter hP_meas.compl) hcongr, setIntegral_const, smul_eq_mul,
      mul_neg_one]
  rw [h1, h2]

/-! ### 2. Infinite product Lebesgue measure on `[0, 1]^ℕ` and coordinate slices -/

private noncomputable def unitLeb : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

private instance instIsProbabilityMeasureUnitLeb : IsProbabilityMeasure unitLeb := by
  constructor
  rw [unitLeb, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc]
  norm_num

private noncomputable def infUnitLeb : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ unitLeb)

private instance instIsProbabilityMeasureInfUnitLeb : IsProbabilityMeasure infUnitLeb := by
  unfold infUnitLeb
  infer_instance

private def insertCoord (j : ℕ) (p : ℝ × ({i : ℕ // i ≠ j} → ℝ)) (i : ℕ) : ℝ :=
  if h : i = j then p.1 else p.2 ⟨i, h⟩

private lemma measurable_insertCoord (j : ℕ) : Measurable (insertCoord j) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  by_cases h : i = j
  · subst h
    have heq : (fun p : ℝ × ({k : ℕ // k ≠ i} → ℝ) ↦ insertCoord i p i) = Prod.fst := by
      ext p; simp [insertCoord]
    rw [heq]; exact measurable_fst
  · have heq : (fun p : ℝ × ({k : ℕ // k ≠ j} → ℝ) ↦ insertCoord j p i) =
        fun p ↦ p.2 ⟨i, h⟩ := by
      ext p; simp [insertCoord, h]
    rw [heq]
    exact (measurable_pi_apply (⟨i, h⟩ : {k : ℕ // k ≠ j})).comp measurable_snd

private lemma map_insertCoord_infUnitLeb (j : ℕ) :
    (unitLeb.prod (Measure.infinitePi (fun _ : {i : ℕ // i ≠ j} ↦ unitLeb))).map
        (insertCoord j) =
      infUnitLeb := by
  refine Measure.eq_infinitePi (fun _ : ℕ ↦ unitLeb) fun s A hA ↦ ?_
  rw [Measure.map_apply (measurable_insertCoord j)
    (MeasurableSet.pi s.countable_toSet fun i _ ↦ hA i)]
  let s' : Finset {i : ℕ // i ≠ j} := s.subtype (fun i ↦ i ≠ j)
  have hpre : insertCoord j ⁻¹' Set.pi (s : Set ℕ) A =
      (if j ∈ s then A j else Set.univ) ×ˢ
        Set.pi (s' : Set {i : ℕ // i ≠ j}) (fun k ↦ A k.1) := by
    ext ⟨r, t'⟩
    simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, mem_prod]
    constructor
    · intro h
      refine ⟨?_, fun k hk ↦ ?_⟩
      · split_ifs with hj
        · simpa [insertCoord] using h j hj
        · exact mem_univ r
      · have hks : k.1 ∈ s := Finset.mem_subtype.mp hk
        simpa [insertCoord, k.2] using h k.1 hks
    · rintro ⟨hr, ht'⟩ i hi
      by_cases hij : i = j
      · subst hij
        simp only [hi, ↓reduceIte] at hr
        simpa [insertCoord] using hr
      · have his' : (⟨i, hij⟩ : {k : ℕ // k ≠ j}) ∈ s' := Finset.mem_subtype.mpr hi
        simpa [insertCoord, hij] using ht' ⟨i, hij⟩ his'
  have hprod_s' : (∏ k ∈ s', unitLeb (A k.1)) = ∏ i ∈ s.erase j, unitLeb (A i) := by
    refine Finset.prod_bij (fun k _ ↦ k.1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro k hk
      exact Finset.mem_erase.mpr ⟨k.2, Finset.mem_subtype.mp hk⟩
    · intro k₁ _ k₂ _ h
      exact Subtype.ext h
    · intro i hi
      obtain ⟨hij, his⟩ := Finset.mem_erase.mp hi
      exact ⟨⟨i, hij⟩, Finset.mem_subtype.mpr his, rfl⟩
  rw [hpre, Measure.prod_prod,
    Measure.infinitePi_pi _ (fun k _ ↦ hA k.1), hprod_s']
  by_cases hj : j ∈ s
  · simp only [hj, ↓reduceIte]
    exact Finset.mul_prod_erase s (fun i ↦ unitLeb (A i)) hj
  · simp only [hj, ↓reduceIte, measure_univ, one_mul, Finset.erase_eq_of_notMem hj]

private def clamp01 (r : ℝ) : ℝ :=
  max 0 (min 1 r)

private lemma clamp01_mem_Icc (r : ℝ) : clamp01 r ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma abs_clamp01_le_one (r : ℝ) : |clamp01 r| ≤ 1 := by
  rw [abs_of_nonneg (clamp01_mem_Icc r).1]
  exact (clamp01_mem_Icc r).2

private lemma clamp01_eq_self {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) : clamp01 r = r := by
  simp [clamp01, min_eq_right hr.2, max_eq_right hr.1]

private lemma measurable_clamp01 : Measurable clamp01 :=
  measurable_const.max (measurable_const.min measurable_id)

/-- If $\sum_i |c_i| < \infty$ and $c_j \ne 0$, the zero set of $t \mapsto \sum_i c_i \,
\mathrm{clamp}_{[0,1]}(t_i)$ has measure $0$ under `infUnitLeb`. -/
private lemma infUnitLeb_tsum_eq_zero {c : ℕ → ℝ} (hsum : Summable (fun i ↦ |c i|))
    {j : ℕ} (hcj : c j ≠ 0) :
    infUnitLeb {t : ℕ → ℝ | (∑' i : ℕ, c i * clamp01 (t i)) = 0} = 0 := by
  let S : Set (ℕ → ℝ) := {t : ℕ → ℝ | (∑' i : ℕ, c i * clamp01 (t i)) = 0}
  have hS_meas : MeasurableSet S := by
    have hfn_meas : Measurable (fun t : ℕ → ℝ ↦ ∑' i : ℕ, c i * clamp01 (t i)) := by
      refine measurable_of_tendsto_metrizable
        (f := fun N (t : ℕ → ℝ) ↦ ∑ i ∈ Finset.range N, c i * clamp01 (t i))
        (fun N ↦ (Finset.range N).measurable_sum fun i _ ↦
          measurable_const.mul (measurable_clamp01.comp (measurable_pi_apply i)))
        (tendsto_pi_nhds.mpr fun t ↦ ?_)
      refine (Summable.of_norm_bounded (hsum) fun i ↦ ?_).hasSum.tendsto_sum_nat
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_clamp01_le_one _)
    exact hfn_meas (measurableSet_singleton 0)
  rw [← map_insertCoord_infUnitLeb j,
    Measure.map_apply (measurable_insertCoord j) hS_meas,
    Measure.prod_apply_symm (hS_meas.preimage (measurable_insertCoord j))]
  suffices hslice : ∀ t' : {i : ℕ // i ≠ j} → ℝ,
      unitLeb ((fun r : ℝ ↦ (r, t')) ⁻¹' (insertCoord j ⁻¹' S)) = 0 by
    simp_rw [hslice]
    simp
  intro t'
  let rem : ℝ := ∑' i : ℕ, if h : i = j then 0 else c i * clamp01 (t' ⟨i, h⟩)
  have hsub : ((fun r : ℝ ↦ (r, t')) ⁻¹' (insertCoord j ⁻¹' S)) ∩ Set.Icc (0 : ℝ) 1 ⊆
      {-rem / c j} := by
    rintro r ⟨hrS, hrIcc⟩
    change (∑' i : ℕ, c i * clamp01 (insertCoord j (r, t') i)) = 0 at hrS
    have hsum_rt : Summable (fun i : ℕ ↦ c i * clamp01 (insertCoord j (r, t') i)) := by
      refine Summable.of_norm_bounded hsum fun i ↦ ?_
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_clamp01_le_one _)
    rw [hsum_rt.tsum_eq_add_tsum_ite j] at hrS
    have hhead : c j * clamp01 (insertCoord j (r, t') j) = c j * r := by
      simp [insertCoord, clamp01_eq_self hrIcc]
    have htail : (∑' i : ℕ, if i = j then 0 else c i * clamp01 (insertCoord j (r, t') i)) =
        rem := by
      refine tsum_congr fun i ↦ ?_
      by_cases hij : i = j <;> simp [hij, insertCoord]
    rw [hhead, htail] at hrS
    rw [mem_singleton_iff, eq_div_iff hcj]
    linarith
  rw [unitLeb, Measure.restrict_apply' measurableSet_Icc]
  exact measure_mono_null hsub Real.volume_singleton

private lemma infUnitLeb_compl_Ioc :
    infUnitLeb {t : ℕ → ℝ | ∀ i : ℕ, t i ∈ Set.Ioc (0 : ℝ) 1}ᶜ = 0 := by
  have heq : {t : ℕ → ℝ | ∀ i : ℕ, t i ∈ Set.Ioc (0 : ℝ) 1} =
      Set.univ.pi (fun _ : ℕ ↦ Set.Ioc (0 : ℝ) 1) := by
    ext t; simp
  have hmeas : MeasurableSet (Set.univ.pi (fun _ : ℕ ↦ Set.Ioc (0 : ℝ) 1)) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
  have hprob : infUnitLeb (Set.univ.pi (fun _ : ℕ ↦ Set.Ioc (0 : ℝ) 1)) = 1 := by
    rw [infUnitLeb, Measure.infinitePi_pi_univ _ (fun _ ↦ measurableSet_Ioc)]
    have h1 : ∀ _ : ℕ, unitLeb (Set.Ioc (0 : ℝ) 1) = 1 := fun _ ↦ by
      rw [unitLeb, Measure.restrict_apply measurableSet_Ioc,
        inter_eq_left.mpr Ioc_subset_Icc_self, Real.volume_Ioc]
      norm_num
    rw [show (fun _ : ℕ ↦ unitLeb (Set.Ioc (0 : ℝ) 1)) = fun _ ↦ 1 from funext h1, tprod_one]
  rw [heq, measure_compl hmeas (measure_ne_top _ _), measure_univ, hprob, tsub_self]

/-! ### 3. Proof of Theorem `T-4` and its $Z_\sigma$ refinement -/

/-- Glicksberg–König–Seever decomposition for signed Baire measures: if
$N \subseteq \mathcal{M}_s(X)$ is a nonempty analytic set satisfying `SatisfiesStar N`, then for
every $\mu \in \mathcal{M}_s(X)$ there exist a Baire function $g : X \to \mathbb{R}$, a Baire set
$B \subseteq X$, and a Baire probability measure $\xi \in \mathcal{P}(N)$ with
$\int_N \|\nu\|\, d\xi(\nu) < \infty$ and barycenter $\hat\lambda$ such that $g = 0$ on $B$,
$\int_X |g|\, d|\hat\lambda| < \infty$, $|\nu|(B) = 0$ for every $\nu \in N$, and
$\mu(E) = \mu(E \cap B) + \int_{E \setminus B} g(x)\, d\hat\lambda(x)$ for every Baire set
$E \subseteq X$. -/
theorem thm_T_4 {N : Set (WeakSignedMeasure X)} (hN_ne : N.Nonempty)
    (hN_anal : IsAnalyticUsco N) (hN_star : SatisfiesStar N)
    (μ : WeakSignedMeasure X) :
    ∃ (g : X → ℝ) (B : Set X) (ξ : WeakSignedMeasure N) (hξ : ξ ∈ probMeasures N)
      (hInt : @Integrable ℝ _ _ N (TauCeti.baire N)
        (fun ν : N ↦ @SignedMeasure.radonNorm X (TauCeti.baire X)
          (toSignedMeasureEquiv X ν.1))
        (nonnegToMeasure hξ.1)),
      let lamHat := baireMeasureBarycenter (nonnegToMeasure hξ.1) ⟨_, hInt, fun _ ↦ le_rfl⟩
      Measurable[TauCeti.baire X] g ∧
      MeasurableSet[TauCeti.baire X] B ∧
      (∀ x ∈ B, g x = 0) ∧
      @Integrable ℝ _ _ X (TauCeti.baire X) g
        (@SignedMeasure.totalVariation X (TauCeti.baire X)
          (toSignedMeasureEquiv X lamHat)) ∧
      (∀ ν ∈ N,
        (@SignedMeasure.totalVariation X (TauCeti.baire X)
          (toSignedMeasureEquiv X ν)) B = 0) ∧
      ∀ E : Set X, MeasurableSet[TauCeti.baire X] E →
        (toSignedMeasureEquiv X μ) E =
          (toSignedMeasureEquiv X μ) (E ∩ B) +
            baireSignedIntegral (toSignedMeasureEquiv X lamHat) ((E \ B).indicator g) := by
  let _ : MeasurableSpace X := TauCeti.baire X
  -- Step 1: Enlarge N to a convexly analytic set Nhat via Observation a1.
  obtain ⟨φ, hφ_usco, hφ_univ⟩ := isAnalyticUsco_iff.mp hN_anal
  let ψ : (ℕ → ℕ) → Set (WeakSignedMeasure X) :=
    fun σ ↦ closure (convexHull ℝ (uscoImage φ (baireCylBox σ)))
  let Nhat : Set (WeakSignedMeasure X) := uscoImage ψ Set.univ
  have hNhat_conv_anal : IsConvexlyAnalytic Nhat :=
    isConvexlyAnalytic_uscoImage_closure_convexHull hφ_usco
  have hN_sub_Nhat : N ⊆ Nhat := by
    intro ν hν
    rw [← hφ_univ, mem_uscoImage_iff] at hν
    obtain ⟨σ, -, hνφ⟩ := hν
    refine mem_uscoImage_iff.mpr ⟨σ, mem_univ σ, subset_closure (subset_convexHull ℝ _ ?_)⟩
    exact subset_uscoImage_of_mem (self_mem_baireCylBox σ) hνφ
  have ⟨ν₀_base, hν₀_base⟩ := hN_ne
  let σ_μ : SignedMeasure X := toSignedMeasureEquiv X μ
  let ρ_μ : Measure X := σ_μ.totalVariation
  obtain ⟨hs_μ_meas, hs_μ_abs, hs_μ_sq, ⟨P_μ, hP_μ_meas, hP_μ_pos, hP_μ_neg⟩, hs_μ_wd⟩ :=
    hahnSign_spec σ_μ
  let s_μ : X → ℝ := hahnSign σ_μ
  -- Step 2: Maximize |μ|(⋃_i U_i) over countable sequences from 𝒰.
  let 𝒰 : Set (Set X) :=
    {U : Set X | MeasurableSet U ∧ ∃ νhat ∈ Nhat,
      ∀ V ⊆ U, MeasurableSet V → σ_μ V ≠ 0 → (toSignedMeasureEquiv X νhat) V ≠ 0}
  have hempty_mem : ∅ ∈ 𝒰 :=
    ⟨MeasurableSet.empty, ν₀_base, hN_sub_Nhat hν₀_base,
      fun V hV _ hne ↦ absurd (by simp [subset_empty_iff.mp hV]) hne⟩
  let S_sup : Set ℝ :=
    {r : ℝ | ∃ U_s : ℕ → Set X, (∀ i, U_s i ∈ 𝒰) ∧ ρ_μ.real (⋃ i, U_s i) = r}
  have hS_ne : S_sup.Nonempty :=
    ⟨0, fun _ ↦ ∅, fun _ ↦ hempty_mem, by simp⟩
  have hS_bdd : BddAbove S_sup := by
    refine ⟨ρ_μ.real Set.univ, ?_⟩
    rintro _ ⟨U_s, -, rfl⟩
    exact measureReal_mono (subset_univ _)
  have hex_approx : ∀ m : ℕ, ∃ U_s : ℕ → Set X, (∀ i, U_s i ∈ 𝒰) ∧
      sSup S_sup - 1 / ((m : ℝ) + 1) < ρ_μ.real (⋃ i, U_s i) := fun m ↦ by
    obtain ⟨r, ⟨U_s, hU_s, rfl⟩, hgt⟩ :=
      (lt_csSup_iff hS_bdd hS_ne).mp
        (sub_lt_self (sSup S_sup) (one_div_pos.mpr (Nat.cast_add_one_pos m)))
    exact ⟨U_s, hU_s, hgt⟩
  choose U_approx hU_approx_mem hU_approx_gt using hex_approx
  let U_seq : ℕ → Set X := fun n ↦ U_approx n.unpair.1 n.unpair.2
  have hU_seq_in : ∀ n, U_seq n ∈ 𝒰 := fun n ↦ hU_approx_mem n.unpair.1 n.unpair.2
  choose hU_seq_meas νhat_seq hνhat_seq_mem hνhat_seq_nz using fun n ↦ hU_seq_in n
  let U : Set X := ⋃ n, U_seq n
  have hU_meas : MeasurableSet U := MeasurableSet.iUnion hU_seq_meas
  have hU_max_val : ρ_μ.real U = sSup S_sup := by
    refine le_antisymm (le_csSup hS_bdd ⟨U_seq, hU_seq_in, rfl⟩) ?_
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    have hsub_m : (⋃ j, U_approx m j) ⊆ U := by
      refine iUnion_subset fun j x hx ↦ mem_iUnion.mpr ⟨Nat.pair m j, ?_⟩
      simpa [U_seq, Nat.unpair_pair] using hx
    have hle_m : ρ_μ.real (⋃ j, U_approx m j) ≤ ρ_μ.real U := measureReal_mono hsub_m
    linarith [hU_approx_gt m]
  have hU_max_disj : ∀ W ∈ 𝒰, W ⊆ Uᶜ → ρ_μ W = 0 := fun W hW hW_sub ↦ by
    let U' : ℕ → Set X := fun k ↦ Nat.casesOn k W U_seq
    have hU'_mem : ∀ k, U' k ∈ 𝒰 := fun k ↦ by cases k <;> simp [U', hW, hU_seq_in]
    have hU'_union : (⋃ k, U' k) = W ∪ U := by
      ext x
      constructor
      · intro hx
        obtain ⟨k, hk⟩ := mem_iUnion.mp hx
        cases k with
        | zero => exact Or.inl hk
        | succ n => exact Or.inr (mem_iUnion.mpr ⟨n, hk⟩)
      · rintro (hxW | hxU)
        · exact mem_iUnion.mpr ⟨0, hxW⟩
        · obtain ⟨n, hxn⟩ := mem_iUnion.mp hxU
          exact mem_iUnion.mpr ⟨n + 1, hxn⟩
    have hle_sup : ρ_μ.real (W ∪ U) ≤ ρ_μ.real U := by
      rw [hU_max_val, ← hU'_union]
      exact le_csSup hS_bdd ⟨U', hU'_mem, rfl⟩
    have hdisj : Disjoint W U := disjoint_compl_left.mono_left hW_sub
    rw [measureReal_union hdisj hU_meas] at hle_sup
    have hW0 : ρ_μ.real W = 0 := le_antisymm (by linarith) measureReal_nonneg
    rwa [measureReal_eq_zero_iff] at hW0
  -- Step 3: Define μhat(E) := μ(E \ U) and prove μhat ⟂ᵥ νhat for all νhat ∈ Nhat.
  let μhat : WeakSignedMeasure X := (toSignedMeasureEquiv X).symm (σ_μ.restrict Uᶜ)
  have hμhat_tv : (toSignedMeasureEquiv X μhat).totalVariation = ρ_μ.restrict Uᶜ := by
    change SignedMeasure.totalVariation (σ_μ.restrict Uᶜ) = ρ_μ.restrict Uᶜ
    exact totalVariation_restrict σ_μ hU_meas.compl
  have hμhat_perp : ∀ νhat ∈ Nhat,
      toSignedMeasureEquiv X μhat ⟂ᵥ toSignedMeasureEquiv X νhat := by
    intro νhat hνhat
    let σ_ν := toSignedMeasureEquiv X νhat
    let f := σ_ν.rnDeriv ρ_μ
    have hf_meas : Measurable f := SignedMeasure.measurable_rnDeriv σ_ν ρ_μ
    have hf_int : Integrable f ρ_μ := SignedMeasure.integrable_rnDeriv σ_ν ρ_μ
    have hsing_part : (σ_ν.singularPart ρ_μ).totalVariation ⟂ₘ ρ_μ := by
      have hms := SignedMeasure.mutuallySingular_singularPart σ_ν ρ_μ
      rwa [SignedMeasure.mutuallySingular_ennreal_iff,
        VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure] at hms
    obtain ⟨S_s, hS_s_meas, hS_s_sing, hS_s_ρ⟩ := hsing_part
    -- Note hsing_part gives (singularPart).totalVariation S_s = 0 and ρ_μ S_sᶜ = 0; set S' := S_sᶜ.
    let S' : Set X := S_sᶜ
    have hS'_meas : MeasurableSet S' := hS_s_meas.compl
    have hρ_S' : ρ_μ S' = 0 := hS_s_ρ
    have hsing_S'c : (σ_ν.singularPart ρ_μ).totalVariation S'ᶜ = 0 := by
      simpa [S'] using hS_s_sing
    let W_pos : Set X := {x ∈ Uᶜ \ S' | 0 < f x}
    let W_neg : Set X := {x ∈ Uᶜ \ S' | f x < 0}
    have hW_pos_meas : MeasurableSet W_pos :=
      (hU_meas.compl.diff hS'_meas).inter (measurableSet_lt measurable_const hf_meas)
    have hW_neg_meas : MeasurableSet W_neg :=
      (hU_meas.compl.diff hS'_meas).inter (measurableSet_lt hf_meas measurable_const)
    have hW_pos_null : ρ_μ W_pos = 0 := by
      refine hU_max_disj W_pos ⟨hW_pos_meas, νhat, hνhat, fun V hV hVm hσV ↦ ?_⟩
        (fun x hx ↦ hx.1.1)
      have hρV_pos : 0 < ρ_μ V :=
        pos_iff_ne_zero.mpr fun h0 ↦ hσV (σ_μ.null_of_totalVariation_zero h0)
      have hsing_V : (σ_ν.singularPart ρ_μ) V = 0 :=
        (σ_ν.singularPart ρ_μ).null_of_totalVariation_zero
          (measure_mono_null (fun x hx ↦ (hV hx).1.2) hsing_S'c)
      have hdecomp := congrArg (fun τ : SignedMeasure X ↦ τ V)
        (σ_ν.singularPart_add_withDensity_rnDeriv_eq ρ_μ).symm
      rw [add_apply, hsing_V, zero_add, withDensityᵥ_apply hf_int hVm] at hdecomp
      rw [hdecomp]
      have hint_pos : 0 < ∫ x in V, f x ∂ρ_μ := by
        rw [setIntegral_pos_iff_support_of_nonneg_ae
          ((ae_restrict_mem hVm).mono fun x hx ↦ (hV hx).2.le)
          hf_int.integrableOn]
        have hsupp : Function.support f ∩ V = V :=
          inter_eq_right.mpr fun x hx ↦ ((hV hx).2).ne'
        rwa [hsupp]
      exact hint_pos.ne'
    have hW_neg_null : ρ_μ W_neg = 0 := by
      refine hU_max_disj W_neg ⟨hW_neg_meas, νhat, hνhat, fun V hV hVm hσV ↦ ?_⟩
        (fun x hx ↦ hx.1.1)
      have hρV_pos : 0 < ρ_μ V :=
        pos_iff_ne_zero.mpr fun h0 ↦ hσV (σ_μ.null_of_totalVariation_zero h0)
      have hsing_V : (σ_ν.singularPart ρ_μ) V = 0 :=
        (σ_ν.singularPart ρ_μ).null_of_totalVariation_zero
          (measure_mono_null (fun x hx ↦ (hV hx).1.2) hsing_S'c)
      have hdecomp := congrArg (fun τ : SignedMeasure X ↦ τ V)
        (σ_ν.singularPart_add_withDensity_rnDeriv_eq ρ_μ).symm
      rw [add_apply, hsing_V, zero_add, withDensityᵥ_apply hf_int hVm] at hdecomp
      rw [hdecomp]
      have hf_neg_int : IntegrableOn (fun x ↦ -f x) V ρ_μ := hf_int.neg.integrableOn
      have hint_pos : 0 < ∫ x in V, -f x ∂ρ_μ := by
        rw [setIntegral_pos_iff_support_of_nonneg_ae
          ((ae_restrict_mem hVm).mono fun x hx ↦ neg_nonneg.mpr (hV hx).2.le) hf_neg_int]
        have hsupp : Function.support (fun x ↦ -f x) ∩ V = V :=
          inter_eq_right.mpr fun x hx ↦ neg_ne_zero.mpr ((hV hx).2).ne
        rwa [hsupp]
      rw [integral_neg] at hint_pos
      exact (neg_pos.mp hint_pos).ne
    let A : Set X := U ∪ S' ∪ W_pos ∪ W_neg
    have hA_meas : MeasurableSet A :=
      ((hU_meas.union hS'_meas).union hW_pos_meas).union hW_neg_meas
    rw [SignedMeasure.mutuallySingular_iff, hμhat_tv]
    refine ⟨A, hA_meas, ?_, ?_⟩
    · rw [Measure.restrict_apply hA_meas]
      have hsub : A ∩ Uᶜ ⊆ S' ∪ W_pos ∪ W_neg := by
        rintro x ⟨(((hxU | hxS') | hxWp) | hxWn), hxUc⟩
        · exact False.elim (hxUc hxU)
        · exact Or.inl (Or.inl hxS')
        · exact Or.inl (Or.inr hxWp)
        · exact Or.inr hxWn
      refine nonpos_iff_eq_zero.mp ?_
      calc ρ_μ (A ∩ Uᶜ)
          ≤ ρ_μ (S' ∪ W_pos ∪ W_neg) := measure_mono hsub
        _ ≤ ρ_μ (S' ∪ W_pos) + ρ_μ W_neg := measure_union_le _ _
        _ ≤ ρ_μ S' + ρ_μ W_pos + ρ_μ W_neg :=
            add_le_add (measure_union_le _ _) le_rfl
        _ = 0 := by simp [hρ_S', hW_pos_null, hW_neg_null]
    · have hsits : SitsOn σ_ν A := by
        rw [sitsOn_iff]
        refine ⟨hA_meas, fun E hE_sub hE_meas ↦ ?_⟩
        have hsing_E : (σ_ν.singularPart ρ_μ) E = 0 :=
          (σ_ν.singularPart ρ_μ).null_of_totalVariation_zero
            (measure_mono_null (fun x hx ↦ fun hxS' ↦ hE_sub hx (Or.inl (Or.inl (Or.inr hxS'))))
              hsing_S'c)
        have hf_zero_E : EqOn f (fun _ ↦ (0 : ℝ)) E := fun x hx ↦ by
          have hxA := hE_sub hx
          have hxUc : x ∈ Uᶜ := fun hxU ↦ hxA (Or.inl (Or.inl (Or.inl hxU)))
          have hxS' : x ∉ S' := fun h ↦ hxA (Or.inl (Or.inl (Or.inr h)))
          have hn_pos : ¬ 0 < f x := fun h ↦ hxA (Or.inl (Or.inr ⟨⟨hxUc, hxS'⟩, h⟩))
          have hn_neg : ¬ f x < 0 := fun h ↦ hxA (Or.inr ⟨⟨hxUc, hxS'⟩, h⟩)
          dsimp only
          linarith
        have hdecomp := congrArg (fun τ : SignedMeasure X ↦ τ E)
          (σ_ν.singularPart_add_withDensity_rnDeriv_eq ρ_μ).symm
        rw [add_apply, hsing_E, zero_add, withDensityᵥ_apply hf_int hE_meas,
          setIntegral_congr_fun hE_meas hf_zero_E, setIntegral_const, smul_zero] at hdecomp
        exact hdecomp
      exact (sitsOn_iff_totalVariation_compl.mp hsits).2
  -- Step 4: Apply Corollary T-2 to μhat and Nhat to obtain B ⊆ Uᶜ.
  obtain ⟨H, hH_cnt, hH_bdd, hH_lub⟩ := satisfiesStar_iff.mp hN_star
  obtain ⟨B₀, hB₀_meas, hμhat_B₀, hNhat_B₀⟩ :=
    cor_T_2 hNhat_conv_anal hμhat_perp hH_cnt hH_bdd
  let B : Set X := B₀ \ U
  have hB_meas : MeasurableSet B := hB₀_meas.diff hU_meas
  have hB_disj_U : Disjoint B U := disjoint_sdiff_left
  have hρ_compl_BU : ρ_μ (B ∪ U)ᶜ = 0 := by
    have hμhat_B₀c : (ρ_μ.restrict Uᶜ) B₀ᶜ = 0 := by
      rw [← hμhat_tv]
      exact (sitsOn_iff_totalVariation_compl.mp hμhat_B₀).2
    rw [Measure.restrict_apply hB₀_meas.compl] at hμhat_B₀c
    have heq : (B ∪ U)ᶜ = B₀ᶜ ∩ Uᶜ := by
      ext x; simp [B]
    rwa [heq]
  have hN_B_null : ∀ ν ∈ N, (toSignedMeasureEquiv X ν).totalVariation B = 0 := fun ν hν ↦ by
    obtain ⟨_, ⟨h₀, hh₀, rfl⟩, -⟩ :=
      (lt_isLUB_iff (hH_lub ν hν)).mp (sub_lt_self _ zero_lt_one)
    have hcsInf : sInf {y : ℝ | ∃ h ∈ H,
        (toSignedMeasureEquiv X ν).radonNorm - evalBCF ν h = y} = 0 := by
      refine IsGLB.csInf_eq ⟨?_, ?_⟩ ⟨_, h₀, hh₀, rfl⟩
      · rintro _ ⟨h, hh, rfl⟩
        exact sub_nonneg.mpr ((hH_lub ν hν).1 ⟨h, hh, rfl⟩)
      · intro b hb
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨_, ⟨h, hh, rfl⟩, hgt⟩ :=
          (lt_isLUB_iff (hH_lub ν hν)).mp (sub_lt_self _ hε)
        linarith [hb ⟨h, hh, rfl⟩]
    have hle := (hNhat_B₀ ν (hN_sub_Nhat hν)).2 ⟨h₀, hh₀⟩
    rw [hcsInf, mul_zero] at hle
    have hB₀_zero : (toSignedMeasureEquiv X ν).totalVariation.real B₀ = 0 :=
      le_antisymm hle measureReal_nonneg
    rw [measureReal_eq_zero_iff] at hB₀_zero
    exact measure_mono_null sdiff_subset hB₀_zero
  -- Step 5: Represent each νhat_seq i as barycenter of ρ_i on N, extract g_i and weights κ_i > 0.
  have hnormN_meas : Measurable[TauCeti.baire N]
      (fun ν : N ↦ (toSignedMeasureEquiv X ν.1).radonNorm) :=
    measurable_baire_radonNorm_of_satisfiesStar hN_ne hN_star
  have hex_bary_i : ∀ i : ℕ, ∃ (ρ_i : @Measure N (TauCeti.baire N)) (C_i : ℝ),
      @IsProbabilityMeasure N (TauCeti.baire N) ρ_i ∧
      0 ≤ C_i ∧
      @Integrable ℝ _ _ N (TauCeti.baire N)
        (fun ν : N ↦ (toSignedMeasureEquiv X ν.1).radonNorm) ρ_i ∧
      (@MeasureTheory.integral N ℝ _ _ (TauCeti.baire N) ρ_i
        (fun ν : N ↦ (toSignedMeasureEquiv X ν.1).radonNorm)) ≤ C_i ∧
      ∀ E : Set X, MeasurableSet E →
        (toSignedMeasureEquiv X (νhat_seq i)) E =
          @MeasureTheory.integral N ℝ _ _ (TauCeti.baire N) ρ_i
            (fun ν : N ↦ (toSignedMeasureEquiv X ν.1) E) := fun i ↦ by
    obtain ⟨σ_i, -, hmem_ψ⟩ := mem_uscoImage_iff.mp (hνhat_seq_mem i)
    let K_i : Set (WeakSignedMeasure X) := uscoImage φ (baireCylBox σ_i)
    have hK_i_comp : IsCompact K_i := hφ_usco.isCompact_uscoImage (isCompact_baireCylBox σ_i)
    have hK_i_sub : K_i ⊆ N := by
      rw [← hφ_univ]; exact uscoImage_mono φ (subset_univ _)
    change νhat_seq i ∈ closure (convexHull ℝ K_i) at hmem_ψ
    rw [closure_convexHull_eq_baireBarycenter hK_i_comp] at hmem_ψ
    obtain ⟨ξ_i, hξ_i, hξ_i_eq⟩ := hmem_ψ
    obtain ⟨C_i, hC_i_nn, hC_i_bd⟩ := exists_radonNorm_le_of_isCompact hK_i_comp
    let m_Ki : @Measure K_i (TauCeti.baire K_i) := nonnegToMeasure hξ_i.1
    have hm_Ki_fin : @IsFiniteMeasure K_i (TauCeti.baire K_i) m_Ki :=
      isFiniteMeasure_nonnegToMeasure hξ_i.1
    have hm_Ki_prob : @IsProbabilityMeasure K_i (TauCeti.baire K_i) m_Ki := by
      let _ : MeasurableSpace K_i := TauCeti.baire K_i
      refine ⟨?_⟩
      have h1 := hξ_i.2
      rw [toSignedMeasure_eq_nonnegToMeasure hξ_i.1,
        Measure.toSignedMeasure_apply_measurable MeasurableSet.univ, measureReal_def] at h1
      rw [← ENNReal.ofReal_toReal (measure_ne_top m_Ki Set.univ), h1, ENNReal.ofReal_one]
    let ι_i : K_i → N := fun m ↦ ⟨m.1, hK_i_sub m.2⟩
    have hι_meas : @Measurable K_i N (TauCeti.baire K_i) (TauCeti.baire N) ι_i :=
      (continuous_subtype_val.subtype_mk _).measurable_baire
    let ρ_i : @Measure N (TauCeti.baire N) :=
      @Measure.map K_i N (TauCeti.baire K_i) (TauCeti.baire N) ι_i m_Ki
    let _ : MeasurableSpace K_i := TauCeti.baire K_i
    let _ : MeasurableSpace N := TauCeti.baire N
    have hρ_i_prob : IsProbabilityMeasure ρ_i :=
      ⟨by rw [Measure.map_apply hι_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
    have hint_Ki : Integrable (fun m : K_i ↦ (toSignedMeasureEquiv X m.1).radonNorm) m_Ki :=
      Integrable.of_bound ((hnormN_meas.comp hι_meas).aestronglyMeasurable) C_i
        (ae_of_all _ fun m ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (SignedMeasure.radonNorm_nonneg _)]
          exact hC_i_bd m)
    have hint_N : Integrable (fun ν : N ↦ (toSignedMeasureEquiv X ν.1).radonNorm) ρ_i :=
      (integrable_map_measure hnormN_meas.aestronglyMeasurable hι_meas.aemeasurable).mpr hint_Ki
    have hle_Ci : (∫ ν : N, (toSignedMeasureEquiv X ν.1).radonNorm ∂ρ_i) ≤ C_i := by
      rw [integral_map hι_meas.aemeasurable hnormN_meas.aestronglyMeasurable]
      calc (∫ m : K_i, (toSignedMeasureEquiv X m.1).radonNorm ∂m_Ki)
          ≤ ∫ _ : K_i, C_i ∂m_Ki := integral_mono hint_Ki (integrable_const C_i) hC_i_bd
        _ = C_i := by simp
    refine ⟨ρ_i, C_i, hρ_i_prob, hC_i_nn, hint_N, hle_Ci, fun E hE ↦ ?_⟩
    rw [← hξ_i_eq, baireBarycenter_apply hK_i_comp hξ_i hE]
    have hE_meas_N : Measurable (fun ν : N ↦ (toSignedMeasureEquiv X ν.1) E) :=
      (measurable_baire_signedMeasure_apply hE).comp continuous_subtype_val.measurable_baire
    exact (integral_map hι_meas.aemeasurable hE_meas_N.aestronglyMeasurable).symm
  choose ρ_seq C_seq hρ_seq_prob hC_seq_nn hρ_seq_int hρ_seq_le hνhat_seq_bary using hex_bary_i
  let f_seq : ℕ → X → ℝ := fun i ↦ (toSignedMeasureEquiv X (νhat_seq i)).rnDeriv ρ_μ
  let g_seq : ℕ → X → ℝ := fun i ↦ Bᶜ.indicator (fun x ↦ s_μ x * f_seq i x)
  have hg_seq_meas : ∀ i, Measurable (g_seq i) := fun i ↦
    (hs_μ_meas.mul (SignedMeasure.measurable_rnDeriv _ ρ_μ)).indicator hB_meas.compl
  have hg_seq_int : ∀ i, Integrable (g_seq i) ρ_μ := fun i ↦ by
    refine ((SignedMeasure.integrable_rnDeriv (toSignedMeasureEquiv X (νhat_seq i)) ρ_μ).norm.mono'
      (hg_seq_meas i).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_))
    by_cases hx : x ∈ Bᶜ
    · dsimp only [g_seq]
      rw [indicator_of_mem hx, Real.norm_eq_abs, abs_mul,
        show s_μ x = hahnSign σ_μ x from rfl, hs_μ_abs x, one_mul, Real.norm_eq_abs]
    · dsimp only [g_seq]
      rw [indicator_of_notMem hx, norm_zero]
      exact norm_nonneg _
  -- Extract singular support S_i of each νhat_seq i wrt ρ_μ and check s_μ * g_i =ᵐ[ρ_μ] f_i.
  have hex_sing_i : ∀ i : ℕ, ∃ S_i : Set X, MeasurableSet S_i ∧ ρ_μ S_i = 0 ∧
      ((toSignedMeasureEquiv X (νhat_seq i)).singularPart ρ_μ).totalVariation S_iᶜ = 0 := by
    intro i
    have hms :=
      SignedMeasure.mutuallySingular_singularPart (toSignedMeasureEquiv X (νhat_seq i)) ρ_μ
    rw [SignedMeasure.mutuallySingular_ennreal_iff,
      VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure] at hms
    obtain ⟨T, hT_meas, hT_sing, hT_ρ⟩ := hms
    exact ⟨Tᶜ, hT_meas.compl, hT_ρ, by simpa using hT_sing⟩
  choose S_seq hS_seq_meas hS_seq_ρ hS_seq_sing using hex_sing_i
  -- Notice νhat_seq i has total variation 0 on B, so f_seq i = 0 ρ_μ-a.e. on B!
  have hνhat_B_null : ∀ i, (toSignedMeasureEquiv X (νhat_seq i)).totalVariation B = 0 := fun i ↦ by
    have hsits : SitsOn (toSignedMeasureEquiv X (νhat_seq i)) Bᶜ := by
      rw [sitsOn_iff]
      refine ⟨hB_meas.compl, fun E hE_sub hE_meas ↦ ?_⟩
      rw [compl_compl] at hE_sub
      rw [hνhat_seq_bary i E hE_meas]
      have hzero : (fun ν : N ↦ (toSignedMeasureEquiv X ν.1) E) = 0 := by
        ext ν
        exact (toSignedMeasureEquiv X ν.1).null_of_totalVariation_zero
          (measure_mono_null hE_sub (hN_B_null ν.1 ν.2))
      simp [hzero]
    simpa using (sitsOn_iff_totalVariation_compl.mp hsits).2
  have hf_seq_B_ae : ∀ i, (fun x ↦ s_μ x * g_seq i x) =ᵐ[ρ_μ] f_seq i := fun i ↦ by
    have hf_int_i := SignedMeasure.integrable_rnDeriv (toSignedMeasureEquiv X (νhat_seq i)) ρ_μ
    have hsing_le : ((toSignedMeasureEquiv X (νhat_seq i)).singularPart ρ_μ).totalVariation ≤
        (toSignedMeasureEquiv X (νhat_seq i)).totalVariation := by
      rw [SignedMeasure.singularPart_totalVariation, SignedMeasure.totalVariation]
      exact add_le_add (Measure.singularPart_le _ _) (Measure.singularPart_le _ _)
    have hzero_on_B : ∀ E ⊆ B, MeasurableSet E → ∫ x in E, f_seq i x ∂ρ_μ = 0 :=
      fun E hEB hEm ↦ by
        have h1 : (toSignedMeasureEquiv X (νhat_seq i)) E = 0 :=
          (toSignedMeasureEquiv X (νhat_seq i)).null_of_totalVariation_zero
            (measure_mono_null hEB (hνhat_B_null i))
        have h2 : ((toSignedMeasureEquiv X (νhat_seq i)).singularPart ρ_μ) E = 0 :=
          ((toSignedMeasureEquiv X (νhat_seq i)).singularPart ρ_μ).null_of_totalVariation_zero
            (nonpos_iff_eq_zero.mp ((hsing_le E).trans
              (by simp [measure_mono_null hEB (hνhat_B_null i)])))
        have hdecomp := congrArg (fun τ : SignedMeasure X ↦ τ E)
          ((toSignedMeasureEquiv X (νhat_seq i)).singularPart_add_withDensity_rnDeriv_eq ρ_μ).symm
        rw [add_apply, h1, h2, zero_add, withDensityᵥ_apply hf_int_i hEm] at hdecomp
        exact hdecomp.symm
    have hB_pos_null : ρ_μ {x ∈ B | 0 < f_seq i x} = 0 := by
      by_contra hne
      have hpos : 0 < ρ_μ {x ∈ B | 0 < f_seq i x} := pos_iff_ne_zero.mpr hne
      have hm : MeasurableSet {x ∈ B | 0 < f_seq i x} :=
        hB_meas.inter (measurableSet_lt measurable_const (SignedMeasure.measurable_rnDeriv _ ρ_μ))
      have hint_pos : 0 < ∫ x in {x ∈ B | 0 < f_seq i x}, f_seq i x ∂ρ_μ := by
        rw [setIntegral_pos_iff_support_of_nonneg_ae
          ((ae_restrict_mem hm).mono fun x hx ↦ hx.2.le)
          hf_int_i.integrableOn]
        have hsupp : Function.support (f_seq i) ∩ {x ∈ B | 0 < f_seq i x} =
            {x ∈ B | 0 < f_seq i x} := inter_eq_right.mpr fun x hx ↦ hx.2.ne'
        rwa [hsupp]
      exact hint_pos.ne' (hzero_on_B _ (fun x hx ↦ hx.1) hm)
    have hB_neg_null : ρ_μ {x ∈ B | f_seq i x < 0} = 0 := by
      by_contra hne
      have hpos : 0 < ρ_μ {x ∈ B | f_seq i x < 0} := pos_iff_ne_zero.mpr hne
      have hm : MeasurableSet {x ∈ B | f_seq i x < 0} :=
        hB_meas.inter (measurableSet_lt (SignedMeasure.measurable_rnDeriv _ ρ_μ) measurable_const)
      have hf_neg_int : IntegrableOn (fun x ↦ -f_seq i x) {x ∈ B | f_seq i x < 0} ρ_μ :=
        hf_int_i.neg.integrableOn
      have hint_pos : 0 < ∫ x in {x ∈ B | f_seq i x < 0}, -f_seq i x ∂ρ_μ := by
        rw [setIntegral_pos_iff_support_of_nonneg_ae
          ((ae_restrict_mem hm).mono fun x hx ↦ neg_nonneg.mpr hx.2.le) hf_neg_int]
        have hsupp : Function.support (fun x ↦ -f_seq i x) ∩ {x ∈ B | f_seq i x < 0} =
            {x ∈ B | f_seq i x < 0} := inter_eq_right.mpr fun x hx ↦ neg_ne_zero.mpr hx.2.ne
        rwa [hsupp]
      rw [integral_neg] at hint_pos
      exact (neg_pos.mp hint_pos).ne (hzero_on_B _ (fun x hx ↦ hx.1) hm)
    have hnull : ρ_μ ({x ∈ B | 0 < f_seq i x} ∪ {x ∈ B | f_seq i x < 0}) = 0 :=
      measure_union_null hB_pos_null hB_neg_null
    filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx
    by_cases hxB : x ∈ B
    · have hfx0 : f_seq i x = 0 := by
        have h1 : ¬ 0 < f_seq i x := fun h ↦ hx (Or.inl ⟨hxB, h⟩)
        have h2 : ¬ f_seq i x < 0 := fun h ↦ hx (Or.inr ⟨hxB, h⟩)
        linarith
      have hxBc : x ∉ Bᶜ := fun h ↦ h hxB
      simp [g_seq, hxBc, hfx0]
    · have hxBc : x ∈ Bᶜ := hxB
      dsimp only [g_seq]
      rw [indicator_of_mem hxBc, ← mul_assoc,
        show s_μ x = hahnSign σ_μ x from rfl, hs_μ_sq x, one_mul]
  -- Also check ρ_μ {x ∈ U_seq j | g_seq j x = 0} = 0 for every j!
  have hg_seq_nz_on_Uj : ∀ j : ℕ, ρ_μ {x ∈ U_seq j | g_seq j x = 0} = 0 := fun j ↦ by
    have hf_int_j := SignedMeasure.integrable_rnDeriv (toSignedMeasureEquiv X (νhat_seq j)) ρ_μ
    let Z_j : Set X := {x ∈ U_seq j \ S_seq j | f_seq j x = 0}
    have hZ_j_meas : MeasurableSet Z_j :=
      ((hU_seq_meas j).diff (hS_seq_meas j)).inter
        ((SignedMeasure.measurable_rnDeriv _ ρ_μ) (measurableSet_singleton 0))
    have hνhat_zero_on_Z : ∀ V ⊆ Z_j, MeasurableSet V →
        (toSignedMeasureEquiv X (νhat_seq j)) V = 0 := fun V hVZ hVm ↦ by
      have hsing_V : ((toSignedMeasureEquiv X (νhat_seq j)).singularPart ρ_μ) V = 0 :=
        ((toSignedMeasureEquiv X (νhat_seq j)).singularPart ρ_μ).null_of_totalVariation_zero
          (measure_mono_null (fun x hx ↦ (hVZ hx).1.2) (hS_seq_sing j))
      have hdecomp := congrArg (fun τ : SignedMeasure X ↦ τ V)
        ((toSignedMeasureEquiv X (νhat_seq j)).singularPart_add_withDensity_rnDeriv_eq ρ_μ).symm
      rw [add_apply, hsing_V, zero_add, withDensityᵥ_apply hf_int_j hVm,
        setIntegral_congr_fun hVm (fun x hx ↦ (hVZ hx).2), setIntegral_const, smul_zero] at hdecomp
      exact hdecomp
    have hσ_ZP : σ_μ (Z_j ∩ P_μ) = 0 := by
      by_contra hne
      exact hνhat_seq_nz j (Z_j ∩ P_μ) (fun x hx ↦ hx.1.1.1) (hZ_j_meas.inter hP_μ_meas) hne
        (hνhat_zero_on_Z _ inter_subset_left (hZ_j_meas.inter hP_μ_meas))
    have hσ_ZPc : σ_μ (Z_j ∩ P_μᶜ) = 0 := by
      by_contra hne
      exact hνhat_seq_nz j (Z_j ∩ P_μᶜ) (fun x hx ↦ hx.1.1.1) (hZ_j_meas.inter hP_μ_meas.compl) hne
        (hνhat_zero_on_Z _ inter_subset_left (hZ_j_meas.inter hP_μ_meas.compl))
    have hρ_ZP : ρ_μ (Z_j ∩ P_μ) = 0 := by
      rw [hP_μ_pos _ inter_subset_right (hZ_j_meas.inter hP_μ_meas),
        measureReal_eq_zero_iff] at hσ_ZP
      exact hσ_ZP
    have hρ_ZPc : ρ_μ (Z_j ∩ P_μᶜ) = 0 := by
      rw [hP_μ_neg _ inter_subset_right (hZ_j_meas.inter hP_μ_meas.compl), neg_eq_zero,
        measureReal_eq_zero_iff] at hσ_ZPc
      exact hσ_ZPc
    have hρ_Zj : ρ_μ Z_j = 0 := by
      rw [← inter_union_compl Z_j P_μ]
      exact measure_union_null hρ_ZP hρ_ZPc
    have hsub : {x ∈ U_seq j | g_seq j x = 0} ⊆ S_seq j ∪ Z_j := fun x ⟨hxU, hxg0⟩ ↦ by
      by_cases hxS : x ∈ S_seq j
      · exact Or.inl hxS
      · right
        refine ⟨⟨hxU, hxS⟩, ?_⟩
        have hxBc : x ∈ Bᶜ := fun hxB ↦
          hB_disj_U.notMem_of_mem_left hxB (mem_iUnion.mpr ⟨j, hxU⟩)
        simp only [g_seq, indicator_of_mem hxBc, mul_eq_zero] at hxg0
        rcases hxg0 with hs0 | hf0
        · exfalso
          have habs := hs_μ_abs x
          change |s_μ x| = 1 at habs
          rw [hs0, abs_zero] at habs
          exact zero_ne_one habs
        · exact hf0
    exact measure_mono_null hsub (measure_union_null (hS_seq_ρ j) hρ_Zj)
  -- Choose positive weights κ_i > 0.
  let κ : ℕ → ℝ := fun i ↦
    ((1 / 2 : ℝ) ^ (i + 1)) /
      max 1 (max (C_seq i) ((∫ x, |g_seq i x| ∂ρ_μ) + 1))
  have hκ_pos : ∀ i, 0 < κ i := fun i ↦
    div_pos (by positivity) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hκ_le_geom : ∀ i, κ i ≤ (1 / 2 : ℝ) ^ (i + 1) := fun i ↦
    div_le_self (by positivity) (le_max_left _ _)
  have hκ_norm_le : ∀ i,
      κ i * (@MeasureTheory.integral N ℝ _ _ (TauCeti.baire N) (ρ_seq i)
        (fun ν : N ↦ (toSignedMeasureEquiv X ν.1).radonNorm)) ≤ (1 / 2 : ℝ) ^ (i + 1) :=
    fun i ↦ by
      have hden_pos : (0 : ℝ) < max 1 (max (C_seq i) ((∫ x, |g_seq i x| ∂ρ_μ) + 1)) :=
        lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hle_den : (@MeasureTheory.integral N ℝ _ _ (TauCeti.baire N) (ρ_seq i)
          (fun ν : N ↦ (toSignedMeasureEquiv X ν.1).radonNorm)) ≤
          max 1 (max (C_seq i) ((∫ x, |g_seq i x| ∂ρ_μ) + 1)) :=
        (hρ_seq_le i).trans ((le_max_left _ _).trans (le_max_right _ _))
      dsimp only [κ]
      rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
      exact mul_le_mul_of_nonneg_left hle_den (by positivity)
  have hκ_g_le : ∀ i, κ i * (∫ x, |g_seq i x| ∂ρ_μ) ≤ (1 / 2 : ℝ) ^ (i + 1) := fun i ↦ by
    have hden_pos : (0 : ℝ) < max 1 (max (C_seq i) ((∫ x, |g_seq i x| ∂ρ_μ) + 1)) :=
      lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hle_den : (∫ x, |g_seq i x| ∂ρ_μ) ≤
        max 1 (max (C_seq i) ((∫ x, |g_seq i x| ∂ρ_μ) + 1)) :=
      ((lt_add_one _).le.trans (le_max_right _ _)).trans (le_max_right _ _)
    dsimp only [κ]
    rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
    exact mul_le_mul_of_nonneg_left hle_den (by positivity)
  have htsum_geom_enn : ∑' i : ℕ, ((2⁻¹ : ℝ≥0∞) ^ (i + 1)) = 1 := by
    rw [ENNReal.tsum_geometric_add_one]
    have hhalf : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
      calc (1 : ℝ≥0∞) - 2⁻¹ = (2⁻¹ + 2⁻¹) - 2⁻¹ := by
            rw [← two_mul, ENNReal.mul_inv_cancel (by simp) (by simp)]
        _ = 2⁻¹ := ENNReal.add_sub_cancel_right (by simp)
    rw [hhalf, inv_inv, ENNReal.inv_mul_cancel (by simp) (by simp)]
  -- Step 6: Define V := {x ∈ U | ∑_i κ_i |g_i(x)| < ∞} and apply Fubini on X × [0, 1]^ℕ.
  let sumGEnn : X → ℝ≥0∞ := fun x ↦ ∑' i : ℕ, ENNReal.ofReal (κ i * |g_seq i x|)
  have hterm_enn_meas : ∀ i : ℕ, Measurable (fun x : X ↦ ENNReal.ofReal (κ i * |g_seq i x|)) :=
    fun i ↦ (measurable_const.mul (continuous_abs.measurable.comp (hg_seq_meas i))).ennreal_ofReal
  have hsumGEnn_meas : Measurable sumGEnn := by
    have heq : sumGEnn = fun x ↦ ⨆ n : ℕ, ∑ i ∈ Finset.range n,
        ENNReal.ofReal (κ i * |g_seq i x|) := by
      ext x; exact ENNReal.tsum_eq_iSup_nat
    rw [heq]
    exact Measurable.iSup fun n ↦ (Finset.range n).measurable_sum fun i _ ↦ hterm_enn_meas i
  let V : Set X := U ∩ {x : X | sumGEnn x < ⊤}
  have hV_meas : MeasurableSet V :=
    hU_meas.inter (hsumGEnn_meas measurableSet_Iio)
  have hV_summable : ∀ x ∈ V, Summable (fun i : ℕ ↦ κ i * |g_seq i x|) := fun x hx ↦ by
    have hlt : sumGEnn x < ⊤ := hx.2
    refine summable_of_sum_range_le (fun i ↦ mul_nonneg (hκ_pos i).le (abs_nonneg _))
      (c := (sumGEnn x).toReal) fun N_k ↦ ?_
    have hle_enn : ENNReal.ofReal (∑ i ∈ Finset.range N_k, κ i * |g_seq i x|) ≤ sumGEnn x := by
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg (hκ_pos i).le (abs_nonneg _)]
      exact sum_le_tsum (Finset.range N_k)
    exact (ENNReal.ofReal_le_iff_le_toReal hlt.ne).mp hle_enn
  have hρ_U_diff_V : ρ_μ (U \ V) = 0 := by
    have hlint_lt : ∫⁻ x, sumGEnn x ∂ρ_μ < ⊤ := by
      dsimp only [sumGEnn]
      rw [lintegral_tsum fun i ↦ (hterm_enn_meas i).aemeasurable]
      have hterm_le : ∀ i,
          (∫⁻ x, ENNReal.ofReal (κ i * |g_seq i x|) ∂ρ_μ) ≤ (2⁻¹ : ℝ≥0∞) ^ (i + 1) := fun i ↦ by
        rw [← ofReal_integral_eq_lintegral_ofReal ((hg_seq_int i).abs.const_mul (κ i))
          (ae_of_all _ fun x ↦ mul_nonneg (hκ_pos i).le (abs_nonneg _)),
          integral_const_mul]
        calc ENNReal.ofReal (κ i * ∫ x, |g_seq i x| ∂ρ_μ)
            ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (i + 1)) := ENNReal.ofReal_le_ofReal (hκ_g_le i)
          _ = (2⁻¹ : ℝ≥0∞) ^ (i + 1) := by
              rw [ENNReal.ofReal_pow (by positivity), one_div,
                ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
      calc (∑' i : ℕ, ∫⁻ x, ENNReal.ofReal (κ i * |g_seq i x|) ∂ρ_μ)
          ≤ ∑' i : ℕ, (2⁻¹ : ℝ≥0∞) ^ (i + 1) := tsum_le_tsum hterm_le
        _ = 1 := htsum_geom_enn
        _ < ⊤ := ENNReal.one_lt_top
    have hae_lt : ∀ᵐ x ∂ρ_μ, sumGEnn x < ⊤ := ae_lt_top hsumGEnn_meas hlint_lt.ne
    have hsub : U \ V ⊆ {x : X | ¬ sumGEnn x < ⊤} := fun x ⟨hxU, hxV⟩ hlt ↦ hxV ⟨hxU, hlt⟩
    exact measure_mono_null hsub (ae_iff.mp hae_lt)
  -- Jointly measurable parameterized family g_param(t, x).
  let g_param : (ℕ → ℝ) → X → ℝ :=
    fun t x ↦ V.indicator (fun y ↦ ∑' i : ℕ, κ i * clamp01 (t i) * g_seq i y) x
  have hg_param_joint_meas : Measurable (fun p : X × (ℕ → ℝ) ↦ g_param p.2 p.1) := by
    refine measurable_of_tendsto_metrizable
      (f := fun N_k (p : X × (ℕ → ℝ)) ↦
        V.indicator (fun y ↦ ∑ i ∈ Finset.range N_k, κ i * clamp01 (p.2 i) * g_seq i y) p.1)
      (fun N_k ↦ ?_) (tendsto_pi_nhds.mpr fun ⟨x, t⟩ ↦ ?_)
    · have hV_prod : MeasurableSet (V ×ˢ (Set.univ : Set (ℕ → ℝ))) :=
        hV_meas.prod MeasurableSet.univ
      have hfn_eq : (fun p : X × (ℕ → ℝ) ↦
          V.indicator (fun y ↦ ∑ i ∈ Finset.range N_k, κ i * clamp01 (p.2 i) * g_seq i y) p.1) =
          (V ×ˢ (Set.univ : Set (ℕ → ℝ))).indicator
            (fun p : X × (ℕ → ℝ) ↦
              ∑ i ∈ Finset.range N_k, κ i * clamp01 (p.2 i) * g_seq i p.1) := by
        ext ⟨x, t⟩
        by_cases hx : x ∈ V <;> simp [hx]
      rw [hfn_eq]
      refine Measurable.indicator ?_ hV_prod
      exact (Finset.range N_k).measurable_sum fun i _ ↦
        (measurable_const.mul (measurable_clamp01.comp ((measurable_pi_apply i).comp
          measurable_snd))).mul ((hg_seq_meas i).comp measurable_fst)
    · by_cases hx : x ∈ V
      · simp only [g_param, indicator_of_mem hx]
        refine (Summable.of_norm_bounded (hV_summable x hx) fun i ↦ ?_).hasSum.tendsto_sum_nat
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (hκ_pos i)]
        calc κ i * |clamp01 (t i)| * |g_seq i x|
            ≤ κ i * 1 * |g_seq i x| :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (abs_clamp01_le_one _) (hκ_pos i).le) (abs_nonneg _)
          _ = κ i * |g_seq i x| := by ring
      · simp [g_param, hx]
  have hae_j : ∀ j : ℕ, ∀ᵐ t ∂infUnitLeb,
      ρ_μ {x ∈ V ∩ U_seq j | g_param t x = 0} = 0 := fun j ↦ by
    let E_j : Set (X × (ℕ → ℝ)) :=
      {p : X × (ℕ → ℝ) | p.1 ∈ V ∩ U_seq j ∧ g_seq j p.1 ≠ 0 ∧ g_param p.2 p.1 = 0}
    have hEj_meas : MeasurableSet E_j := by
      have h1 : MeasurableSet {p : X × (ℕ → ℝ) | p.1 ∈ V ∩ U_seq j} :=
        (hV_meas.inter (hU_seq_meas j)).preimage measurable_fst
      have h2 : MeasurableSet {p : X × (ℕ → ℝ) | g_seq j p.1 ≠ 0} :=
        ((hg_seq_meas j).comp measurable_fst) (measurableSet_singleton (0 : ℝ)).compl
      have h3 : MeasurableSet {p : X × (ℕ → ℝ) | g_param p.2 p.1 = 0} :=
        hg_param_joint_meas (measurableSet_singleton 0)
      exact h1.inter (h2.inter h3)
    have hprod_zero : (ρ_μ.prod infUnitLeb) E_j = 0 := by
      rw [Measure.prod_apply hEj_meas]
      suffices hslice : ∀ x : X, infUnitLeb (Prod.mk x ⁻¹' E_j) = 0 by
        simp_rw [hslice]
        simp
      intro x
      by_cases hx : x ∈ V ∩ U_seq j ∧ g_seq j x ≠ 0
      · have hslice_eq : Prod.mk x ⁻¹' E_j =
            {t : ℕ → ℝ | (∑' i : ℕ, (κ i * g_seq i x) * clamp01 (t i)) = 0} := by
          ext t
          have heq_tsum : (∑' i : ℕ, κ i * clamp01 (t i) * g_seq i x) =
              ∑' i : ℕ, (κ i * g_seq i x) * clamp01 (t i) :=
            tsum_congr fun i ↦ by ring
          simp only [mem_preimage, E_j, mem_ofPred_eq, ne_eq, hx.1, hx.2, not_false_eq_true,
            true_and, g_param, indicator_of_mem hx.1.1, heq_tsum]
        rw [hslice_eq]
        refine infUnitLeb_tsum_eq_zero ?_ (mul_ne_zero (hκ_pos j).ne' hx.2)
        simpa only [abs_mul, abs_of_pos (hκ_pos _)] using hV_summable x hx.1.1
      · have hslice_emp : Prod.mk x ⁻¹' E_j = ∅ := by
          ext t; simp only [mem_preimage, E_j, mem_ofPred_eq, mem_empty_iff_false, iff_false]
          exact fun h ↦ hx ⟨h.1, h.2.1⟩
        simp [hslice_emp]
    rw [Measure.prod_apply_symm hEj_meas,
      lintegral_eq_zero_iff (measurable_measure_prodMk_right hEj_meas)] at hprod_zero
    filter_upwards [hprod_zero] with t ht
    have hsub : {x ∈ V ∩ U_seq j | g_param t x = 0} ⊆
        ((fun y : X ↦ (y, t)) ⁻¹' E_j) ∪ {x ∈ U_seq j | g_seq j x = 0} := fun x ⟨hxVU, hgt0⟩ ↦ by
      by_cases hgj : g_seq j x = 0
      · exact Or.inr ⟨hxVU.2, hgj⟩
      · exact Or.inl ⟨hxVU, hgj, hgt0⟩
    exact measure_mono_null hsub (measure_union_null ht (hg_seq_nz_on_Uj j))
  have hae_Ioc : ∀ᵐ t ∂infUnitLeb, ∀ i : ℕ, t i ∈ Set.Ioc (0 : ℝ) 1 :=
    ae_iff.mpr infUnitLeb_compl_Ioc
  have hae_all : ∀ᵐ t ∂infUnitLeb,
      (∀ i : ℕ, t i ∈ Set.Ioc (0 : ℝ) 1) ∧
        ∀ j : ℕ, ρ_μ {x ∈ V ∩ U_seq j | g_param t x = 0} = 0 :=
    hae_Ioc.and (ae_all_iff.mpr hae_j)
  obtain ⟨t, ht_Ioc, ht_null_j⟩ := hae_all.exists
  let g_t : X → ℝ := g_param t
  have hg_t_meas : Measurable g_t :=
    hg_param_joint_meas.comp (measurable_id.prodMk measurable_const)
  have hg_t_apply_V : ∀ x ∈ V, g_t x = ∑' i : ℕ, κ i * t i * g_seq i x := fun x hx ↦ by
    simp only [g_t, g_param, indicator_of_mem hx]
    refine tsum_congr fun i ↦ ?_
    rw [clamp01_eq_self ⟨(ht_Ioc i).1.le, (ht_Ioc i).2⟩]
  have hρ_V_gt_zero : ρ_μ {x ∈ V | g_t x = 0} = 0 := by
    have hcov : {x ∈ V | g_t x = 0} ⊆ ⋃ j : ℕ, {x ∈ V ∩ U_seq j | g_t x = 0} :=
      fun x ⟨hxV, hgt0⟩ ↦ by
        obtain ⟨j, hxj⟩ := mem_iUnion.mp hxV.1
        exact mem_iUnion.mpr ⟨j, ⟨hxV, hxj⟩, hgt0⟩
    exact measure_mono_null hcov (measure_iUnion_null ht_null_j)
  -- Step 7: Normalize λ := c • ∑_i κ_i t_i ρ_i ∈ 𝒫(N), identify λHat on W', and define g.
  let a_wt : ℕ → ℝ := fun i ↦ κ i * t i
  have ha_pos : ∀ i, 0 < a_wt i := fun i ↦ mul_pos (hκ_pos i) (ht_Ioc i).1
  have ha_le_geom : ∀ i, a_wt i ≤ (1 / 2 : ℝ) ^ (i + 1) := fun i ↦
    (mul_le_of_le_one_right (hκ_pos i).le (ht_Ioc i).2).trans (hκ_le_geom i)
  have ha_sum : Summable a_wt :=
    Summable.of_nonneg_of_le (fun i ↦ (ha_pos i).le) ha_le_geom
      ((summable_geometric_two).comp_injective Nat.succ_injective)
  let s_tot : ℝ := ∑' i : ℕ, a_wt i
  have hs_tot_pos : 0 < s_tot :=
    lt_of_lt_of_le (ha_pos 0) (ha_sum.le_tsum 0 fun i _ ↦ (ha_pos i).le)
  let c : ℝ := s_tot⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hs_tot_pos
  have hca_tsum_one : (∑' i : ℕ, c * a_wt i) = 1 := by
    rw [tsum_mul_left, inv_mul_cancel₀ hs_tot_pos.ne']
  let _ : MeasurableSpace N := TauCeti.baire N
  let ρ_lam : Measure N :=
    Measure.sum (fun i : ℕ ↦ ENNReal.ofReal (c * a_wt i) • ρ_seq i)
  have hρ_lam_prob : IsProbabilityMeasure ρ_lam := by
    refine ⟨?_⟩
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp_rw [smul_apply, smul_eq_mul,
      @IsProbabilityMeasure.measure_univ N _ _ (hρ_seq_prob _), mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ mul_nonneg hc_pos.le (ha_pos i).le)
      (ha_sum.mul_left c), hca_tsum_one, ENNReal.ofReal_one]
  let ξ : WeakSignedMeasure N := ofFiniteBaireMeasure ρ_lam
  have hξ_prob : ξ ∈ probMeasures N := by
    refine ⟨ofFiniteBaireMeasure_mem_nonnegMeasures ρ_lam, ?_⟩
    dsimp only [ξ]
    rw [ofFiniteBaireMeasure_def, LinearEquiv.apply_symm_apply,
      Measure.toSignedMeasure_apply_measurable MeasurableSet.univ, measureReal_def, measure_univ,
      ENNReal.toReal_one]
  have hξ_meas_eq : nonnegToMeasure hξ_prob.1 = ρ_lam :=
    nonnegToMeasure_ofFiniteBaireMeasure ρ_lam
  have hInt_norm : @Integrable ℝ _ _ N (TauCeti.baire N)
      (fun ν : N ↦ (toSignedMeasureEquiv X ν.1).radonNorm) (nonnegToMeasure hξ_prob.1) := by
    let _ : MeasurableSpace N := TauCeti.baire N
    rw [hξ_meas_eq]
    refine ⟨hnormN_meas.aestronglyMeasurable, ?_⟩
    change (∫⁻ ν : N, ‖(toSignedMeasureEquiv X ν.1).radonNorm‖ₑ ∂ρ_lam) < ⊤
    rw [lintegral_sum_measure]
    have henorm_rn : (fun ν : N ↦ ‖(toSignedMeasureEquiv X ν.1).radonNorm‖ₑ) =
        fun ν : N ↦ ENNReal.ofReal ((toSignedMeasureEquiv X ν.1).radonNorm) := by
      ext ν
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (SignedMeasure.radonNorm_nonneg _)]
    have hterm_le : ∀ i : ℕ,
        (∫⁻ ν : N, ‖(toSignedMeasureEquiv X ν.1).radonNorm‖ₑ
          ∂(ENNReal.ofReal (c * a_wt i) • ρ_seq i)) ≤
          ENNReal.ofReal c * (2⁻¹ : ℝ≥0∞) ^ (i + 1) := fun i ↦ by
      rw [lintegral_smul_measure, smul_eq_mul, henorm_rn,
        ← ofReal_integral_eq_lintegral_ofReal (hρ_seq_int i)
          (ae_of_all _ fun _ ↦ SignedMeasure.radonNorm_nonneg _),
        ← ENNReal.ofReal_mul (mul_nonneg hc_pos.le (ha_pos i).le)]
      have h1 : (c * a_wt i) * (∫ ν : N, (toSignedMeasureEquiv X ν.1).radonNorm ∂ρ_seq i) ≤
          c * (1 / 2 : ℝ) ^ (i + 1) := by
        have ht1 : t i ≤ 1 := (ht_Ioc i).2
        have hnn : 0 ≤ ∫ ν : N, (toSignedMeasureEquiv X ν.1).radonNorm ∂ρ_seq i :=
          integral_nonneg fun _ ↦ SignedMeasure.radonNorm_nonneg _
        calc (c * (κ i * t i)) * ∫ ν : N, (toSignedMeasureEquiv X ν.1).radonNorm ∂ρ_seq i
            ≤ (c * (κ i * 1)) * ∫ ν : N, (toSignedMeasureEquiv X ν.1).radonNorm ∂ρ_seq i :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left ht1 (hκ_pos i).le) hc_pos.le) hnn
          _ = c * (κ i * ∫ ν : N, (toSignedMeasureEquiv X ν.1).radonNorm ∂ρ_seq i) := by ring
          _ ≤ c * (1 / 2 : ℝ) ^ (i + 1) := mul_le_mul_of_nonneg_left (hκ_norm_le i) hc_pos.le
      calc ENNReal.ofReal ((c * a_wt i) * ∫ ν : N, (toSignedMeasureEquiv X ν.1).radonNorm ∂ρ_seq i)
          ≤ ENNReal.ofReal (c * (1 / 2 : ℝ) ^ (i + 1)) := ENNReal.ofReal_le_ofReal h1
        _ = ENNReal.ofReal c * (2⁻¹ : ℝ≥0∞) ^ (i + 1) := by
            rw [ENNReal.ofReal_mul hc_pos.le, ENNReal.ofReal_pow (by positivity), one_div,
              ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
    calc (∑' i : ℕ, ∫⁻ ν : N, ‖(toSignedMeasureEquiv X ν.1).radonNorm‖ₑ
            ∂(ENNReal.ofReal (c * a_wt i) • ρ_seq i))
        ≤ ∑' i : ℕ, ENNReal.ofReal c * (2⁻¹ : ℝ≥0∞) ^ (i + 1) := tsum_le_tsum hterm_le
      _ = ENNReal.ofReal c * ∑' i : ℕ, (2⁻¹ : ℝ≥0∞) ^ (i + 1) := ENNReal.tsum_mul_left
      _ = ENNReal.ofReal c := by rw [htsum_geom_enn, mul_one]
      _ < ⊤ := ENNReal.ofReal_lt_top
  let lamHat : WeakSignedMeasure X :=
    baireMeasureBarycenter (nonnegToMeasure hξ_prob.1) ⟨_, hInt_norm, fun _ ↦ le_rfl⟩
  let σ_lam : SignedMeasure X := toSignedMeasureEquiv X lamHat
  -- Setwise series formula for σ_lam and Lebesgue density on W' := {x ∈ V \ ⋃_i S_i | g_t x ≠ 0}.
  let S_union : Set X := ⋃ i : ℕ, S_seq i
  have hS_union_meas : MeasurableSet S_union := MeasurableSet.iUnion hS_seq_meas
  have hρ_S_union : ρ_μ S_union = 0 := measure_iUnion_null hS_seq_ρ
  let W' : Set X := {x ∈ V \ S_union | g_t x ≠ 0}
  have hW'_meas : MeasurableSet W' :=
    (hV_meas.diff hS_union_meas).inter (hg_t_meas (measurableSet_singleton 0).compl)
  let ψ_dens : X → ℝ := W'.indicator (fun x ↦ c * s_μ x * g_t x)
  have hψ_meas : Measurable ψ_dens :=
    ((measurable_const.mul hs_μ_meas).mul hg_t_meas).indicator hW'_meas
  have hψ_int : Integrable ψ_dens ρ_μ := by
    have hg_t_int : Integrable g_t ρ_μ := by
      have hterm_meas : ∀ i, AEStronglyMeasurable
          (fun x ↦ V.indicator (fun y ↦ κ i * t i * g_seq i y) x) ρ_μ := fun i ↦
        ((measurable_const.mul (hg_seq_meas i)).indicator hV_meas).aestronglyMeasurable
      have hbound_sum : (∑' i : ℕ,
          ∫⁻ x, ‖V.indicator (fun y ↦ κ i * t i * g_seq i y) x‖ₑ ∂ρ_μ) ≠ ⊤ := by
        have hle_i : ∀ i : ℕ,
            (∫⁻ x, ‖V.indicator (fun y ↦ κ i * t i * g_seq i y) x‖ₑ ∂ρ_μ) ≤
              (2⁻¹ : ℝ≥0∞) ^ (i + 1) := fun i ↦ by
          have hpt : ∀ x, ‖V.indicator (fun y ↦ κ i * t i * g_seq i y) x‖ₑ ≤
              ENNReal.ofReal (κ i * |g_seq i x|) := fun x ↦ by
            rw [Real.eNorm_eq_ofReal_abs]
            refine ENNReal.ofReal_le_ofReal ?_
            by_cases hx : x ∈ V
            · rw [indicator_of_mem hx, abs_mul, abs_mul, abs_of_pos (hκ_pos i),
                abs_of_pos (ht_Ioc i).1]
              calc κ i * t i * |g_seq i x|
                  ≤ κ i * 1 * |g_seq i x| :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left (ht_Ioc i).2 (hκ_pos i).le) (abs_nonneg _)
                _ = κ i * |g_seq i x| := by ring
            · simp [hx, mul_nonneg (hκ_pos i).le (abs_nonneg _)]
          calc (∫⁻ x, ‖V.indicator (fun y ↦ κ i * t i * g_seq i y) x‖ₑ ∂ρ_μ)
              ≤ ∫⁻ x, ENNReal.ofReal (κ i * |g_seq i x|) ∂ρ_μ := lintegral_mono hpt
            _ = ENNReal.ofReal (κ i * ∫ x, |g_seq i x| ∂ρ_μ) := by
                rw [← ofReal_integral_eq_lintegral_ofReal ((hg_seq_int i).abs.const_mul (κ i))
                  (ae_of_all _ fun x ↦ mul_nonneg (hκ_pos i).le (abs_nonneg _)),
                  integral_const_mul]
            _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (i + 1)) := ENNReal.ofReal_le_ofReal (hκ_g_le i)
            _ = (2⁻¹ : ℝ≥0∞) ^ (i + 1) := by
                rw [ENNReal.ofReal_pow (by positivity), one_div,
                  ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
        exact ne_of_lt ((tsum_le_tsum hle_i).trans_lt (htsum_geom_enn.trans_lt ENNReal.one_lt_top))
      refine ⟨hg_t_meas.aestronglyMeasurable, ?_⟩
      change (∫⁻ x, ‖g_t x‖ₑ ∂ρ_μ) < ⊤
      have hpt_le : ∀ x, ‖g_t x‖ₑ ≤
          ∑' i : ℕ, ‖V.indicator (fun y ↦ κ i * t i * g_seq i y) x‖ₑ := fun x ↦ by
        by_cases hx : x ∈ V
        · rw [hg_t_apply_V x hx, Real.eNorm_eq_ofReal_abs, ← Real.norm_eq_abs]
          have hsum_x : Summable (fun i : ℕ ↦ κ i * t i * g_seq i x) := by
            refine Summable.of_norm_bounded (hV_summable x hx) fun i ↦ ?_
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (hκ_pos i),
              abs_of_pos (ht_Ioc i).1]
            calc κ i * t i * |g_seq i x|
                ≤ κ i * 1 * |g_seq i x| :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left (ht_Ioc i).2 (hκ_pos i).le) (abs_nonneg _)
              _ = κ i * |g_seq i x| := by ring
          have habs_sum : Summable (fun i : ℕ ↦ ‖κ i * t i * g_seq i x‖) := hsum_x.norm
          calc ENNReal.ofReal ‖∑' i : ℕ, κ i * t i * g_seq i x‖
              ≤ ENNReal.ofReal (∑' i : ℕ, ‖κ i * t i * g_seq i x‖) :=
                ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm habs_sum)
            _ = ∑' i : ℕ, ENNReal.ofReal ‖κ i * t i * g_seq i x‖ :=
                ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) habs_sum
            _ = ∑' i : ℕ, ‖V.indicator (fun y ↦ κ i * t i * g_seq i y) x‖ₑ := by
                refine tsum_congr fun i ↦ ?_
                rw [indicator_of_mem hx, Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs]
        · simp only [g_t, g_param, indicator_of_notMem hx, eNorm_zero]
          exact zero_le
      calc (∫⁻ x, ‖g_t x‖ₑ ∂ρ_μ)
          ≤ ∫⁻ x, (∑' i : ℕ, ‖V.indicator (fun y ↦ κ i * t i * g_seq i y) x‖ₑ) ∂ρ_μ :=
            lintegral_mono hpt_le
        _ = ∑' i : ℕ, ∫⁻ x, ‖V.indicator (fun y ↦ κ i * t i * g_seq i y) x‖ₑ ∂ρ_μ :=
            lintegral_tsum fun i ↦ (hterm_meas i).eNorm
        _ < ⊤ := lt_top_iff_ne_top.mpr hbound_sum
    refine ((hg_t_int.norm.const_mul c).mono' hψ_meas.aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_))
    by_cases hx : x ∈ W'
    · dsimp only [ψ_dens]
      rw [indicator_of_mem hx, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hc_pos,
        show s_μ x = hahnSign σ_μ x from rfl, hs_μ_abs x, mul_one, Real.norm_eq_abs]
    · simp only [ψ_dens, indicator_of_notMem hx, norm_zero]
      exact mul_nonneg hc_pos.le (norm_nonneg _)
  have hσ_lam_restrict_W' : σ_lam.restrict W' = ρ_μ.withDensityᵥ ψ_dens := by
    ext A hA
    rw [VectorMeasure.restrict_apply σ_lam hW'_meas hA, withDensityᵥ_apply hψ_int hA]
    let E' := A ∩ W'
    have hE'_meas : MeasurableSet E' := hA.inter hW'_meas
    have hψ_on_A : (∫ x in A, ψ_dens x ∂ρ_μ) = ∫ x in E', c * s_μ x * g_t x ∂ρ_μ := by
      rw [← integral_indicator hA]
      have hind_eq : A.indicator ψ_dens = E'.indicator (fun x ↦ c * s_μ x * g_t x) := by
        ext x
        by_cases hxA : x ∈ A <;> by_cases hxW : x ∈ W' <;> simp [E', ψ_dens, hxA, hxW]
      rw [hind_eq, integral_indicator hE'_meas]
    rw [hψ_on_A]
    change (toSignedMeasureEquiv X lamHat) E' = ∫ x in E', c * s_μ x * g_t x ∂ρ_μ
    rw [baireMeasureBarycenter_apply (nonnegToMeasure hξ_prob.1) ⟨_, hInt_norm, fun _ ↦ le_rfl⟩
      hE'_meas]
    let _ : MeasurableSpace N := TauCeti.baire N
    have hE'_int_N : Integrable (fun ν : N ↦ (toSignedMeasureEquiv X ν.1) E')
        (nonnegToMeasure hξ_prob.1) :=
      hInt_norm.mono'
        (((measurable_baire_signedMeasure_apply hE'_meas).comp
          continuous_subtype_val.measurable_baire).aestronglyMeasurable)
        (ae_of_all _ fun ν ↦ by
          rw [Real.norm_eq_abs]
          exact SignedMeasure.abs_apply_le_radonNorm _ _)
    rw [hξ_meas_eq] at hE'_int_N ⊢
    rw [integral_sum_measure hE'_int_N]
    have hterm_i : ∀ i : ℕ,
        (∫ ν : N, (toSignedMeasureEquiv X ν.1) E' ∂(ENNReal.ofReal (c * a_wt i) • ρ_seq i)) =
          ∫ x in E', c * a_wt i * s_μ x * g_seq i x ∂ρ_μ := fun i ↦ by
      rw [integral_smul_measure, ENNReal.toReal_ofReal (mul_nonneg hc_pos.le (ha_pos i).le),
        smul_eq_mul, ← hνhat_seq_bary i E' hE'_meas]
      have hsing_E' : ((toSignedMeasureEquiv X (νhat_seq i)).singularPart ρ_μ) E' = 0 :=
        ((toSignedMeasureEquiv X (νhat_seq i)).singularPart ρ_μ).null_of_totalVariation_zero
          (measure_mono_null (fun x hx ↦ fun hxSi ↦ hx.2.1.2 (mem_iUnion.mpr ⟨i, hxSi⟩))
            (hS_seq_sing i))
      have hdecomp := congrArg (fun τ : SignedMeasure X ↦ τ E')
        ((toSignedMeasureEquiv X (νhat_seq i)).singularPart_add_withDensity_rnDeriv_eq ρ_μ).symm
      rw [add_apply, hsing_E', zero_add,
        withDensityᵥ_apply (SignedMeasure.integrable_rnDeriv _ ρ_μ) hE'_meas] at hdecomp
      change (toSignedMeasureEquiv X (νhat_seq i)) E' = ∫ x in E', f_seq i x ∂ρ_μ at hdecomp
      rw [setIntegral_congr_ae hE'_meas ((hf_seq_B_ae i).symm.mono fun x hx _ ↦ hx)] at hdecomp
      rw [hdecomp, ← integral_const_mul]
      refine setIntegral_congr_fun hE'_meas fun x _ ↦ ?_
      ring
    simp_rw [hterm_i]
    have hsum_lint : (∑' i : ℕ, ∫⁻ x in E', ‖c * a_wt i * s_μ x * g_seq i x‖ₑ ∂ρ_μ) ≠ ⊤ := by
      have hbd : ∀ i : ℕ,
          (∫⁻ x in E', ‖c * a_wt i * s_μ x * g_seq i x‖ₑ ∂ρ_μ) ≤
            ENNReal.ofReal c * (2⁻¹ : ℝ≥0∞) ^ (i + 1) := fun i ↦ by
        have hpt : ∀ x, ‖c * a_wt i * s_μ x * g_seq i x‖ₑ ≤
            ENNReal.ofReal (c * (κ i * |g_seq i x|)) := fun x ↦ by
          rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_mul, abs_mul, abs_of_pos hc_pos,
            abs_of_pos (ha_pos i), show s_μ x = hahnSign σ_μ x from rfl, hs_μ_abs x, mul_one]
          refine ENNReal.ofReal_le_ofReal ?_
          dsimp only [a_wt]
          calc c * (κ i * t i) * |g_seq i x|
              ≤ c * (κ i * 1) * |g_seq i x| :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left (ht_Ioc i).2 (hκ_pos i).le) hc_pos.le)
                  (abs_nonneg _)
            _ = c * (κ i * |g_seq i x|) := by ring
        calc (∫⁻ x in E', ‖c * a_wt i * s_μ x * g_seq i x‖ₑ ∂ρ_μ)
            ≤ ∫⁻ x, ‖c * a_wt i * s_μ x * g_seq i x‖ₑ ∂ρ_μ := setLIntegral_le_lintegral _ _
          _ ≤ ∫⁻ x, ENNReal.ofReal (c * (κ i * |g_seq i x|)) ∂ρ_μ := lintegral_mono hpt
          _ = ENNReal.ofReal (c * (κ i * ∫ x, |g_seq i x| ∂ρ_μ)) := by
              rw [← ofReal_integral_eq_lintegral_ofReal
                (((hg_seq_int i).abs.const_mul (κ i)).const_mul c)
                (ae_of_all _ fun x ↦ mul_nonneg hc_pos.le
                  (mul_nonneg (hκ_pos i).le (abs_nonneg _))),
                integral_const_mul, integral_const_mul]
          _ ≤ ENNReal.ofReal (c * (1 / 2 : ℝ) ^ (i + 1)) :=
              ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hκ_g_le i) hc_pos.le)
          _ = ENNReal.ofReal c * (2⁻¹ : ℝ≥0∞) ^ (i + 1) := by
              rw [ENNReal.ofReal_mul hc_pos.le, ENNReal.ofReal_pow (by positivity), one_div,
                ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
      refine ne_of_lt ((tsum_le_tsum hbd).trans_lt ?_)
      rw [ENNReal.tsum_mul_left, htsum_geom_enn, mul_one]
      exact ENNReal.ofReal_lt_top
    rw [← integral_tsum (f := fun i x ↦ c * a_wt i * s_μ x * g_seq i x)
      (fun i ↦ (((measurable_const.mul hs_μ_meas).mul (hg_seq_meas i)).aestronglyMeasurable))
      hsum_lint]
    refine setIntegral_congr_fun hE'_meas fun x hx ↦ ?_
    rw [hg_t_apply_V x hx.2.1.1]
    have hpull : (∑' i : ℕ, c * a_wt i * s_μ x * g_seq i x) =
        (c * s_μ x) * ∑' i : ℕ, κ i * t i * g_seq i x := by
      rw [← tsum_mul_left]
      refine tsum_congr fun i ↦ ?_
      dsimp only [a_wt]; ring
    exact hpull
  -- Define g := W'.indicator (fun x ↦ 1 / (c * g_t x)) and verify all conclusions.
  let g : X → ℝ := W'.indicator (fun x ↦ 1 / (c * g_t x))
  have hg_meas : Measurable g :=
    (measurable_const.div (measurable_const.mul hg_t_meas)).indicator hW'_meas
  have hg_zero_B : ∀ x ∈ B, g x = 0 := fun x hxB ↦ by
    have hxW' : x ∉ W' := fun hxW ↦
      hB_disj_U.notMem_of_mem_left hxB hxW.1.1.1
    exact indicator_of_notMem hxW' _
  have htv_W' : σ_lam.totalVariation.restrict W' = ρ_μ.withDensity (fun x ↦ ‖ψ_dens x‖ₑ) := by
    rw [← totalVariation_restrict σ_lam hW'_meas, hσ_lam_restrict_W',
      SignedMeasure.totalVariation_eq_variation, Measure.variation_withDensityᵥ hψ_int]
  have hg_int_lam : Integrable g σ_lam.totalVariation := by
    refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
    change (∫⁻ x, ‖g x‖ₑ ∂σ_lam.totalVariation) < ⊤
    have hind_g : (fun x ↦ ‖g x‖ₑ) = W'.indicator (fun x ↦ ‖g x‖ₑ) := by
      ext x
      by_cases hx : x ∈ W' <;> simp [g, hx]
    rw [hind_g, lintegral_indicator hW'_meas, htv_W',
      lintegral_withDensity_eq_lintegral_mul _ hψ_meas.eNorm (hg_meas.eNorm)]
    have hprod_le_one : ∀ x, ‖ψ_dens x‖ₑ * ‖g x‖ₑ ≤ 1 := fun x ↦ by
      by_cases hx : x ∈ W'
      · have hne : c * g_t x ≠ 0 := mul_ne_zero hc_pos.ne' hx.2
        have hval : |ψ_dens x| * |g x| = 1 := by
          dsimp only [ψ_dens, g]
          rw [indicator_of_mem hx, indicator_of_mem hx,
            show c * s_μ x * g_t x = s_μ x * (c * g_t x) by ring,
            abs_mul, show s_μ x = hahnSign σ_μ x from rfl, hs_μ_abs x, one_mul, abs_div, abs_one]
          exact mul_one_div_cancel (abs_ne_zero.mpr hne)
        rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
          ← ENNReal.ofReal_mul (abs_nonneg _), hval, ENNReal.ofReal_one]
      · simp [g, hx]
    calc (∫⁻ x, (‖ψ_dens x‖ₑ * ‖g x‖ₑ) ∂ρ_μ)
        ≤ ∫⁻ _ : X, (1 : ℝ≥0∞) ∂ρ_μ := lintegral_mono hprod_le_one
      _ = ρ_μ Set.univ := by simp
      _ < ⊤ := measure_lt_top ρ_μ Set.univ
  have hρ_U_diff_W' : ρ_μ (U \ W') = 0 := by
    have hsub : U \ W' ⊆ (U \ V) ∪ S_union ∪ {x ∈ V | g_t x = 0} := fun x ⟨hxU, hxW'⟩ ↦ by
      by_cases hxV : x ∈ V
      · by_cases hxS : x ∈ S_union
        · exact Or.inl (Or.inr hxS)
        · exact Or.inr ⟨hxV, by_contra fun hnz ↦ hxW' ⟨⟨hxV, hxS⟩, hnz⟩⟩
      · exact Or.inl (Or.inl ⟨hxU, hxV⟩)
    exact measure_mono_null hsub
      (measure_union_null (measure_union_null hρ_U_diff_V hρ_S_union) hρ_V_gt_zero)
  refine ⟨g, B, ξ, hξ_prob, hInt_norm, hg_meas, hB_meas, hg_zero_B, hg_int_lam, hN_B_null,
    fun E hE ↦ ?_⟩
  -- Verify equation \eqref{E}: μ(E) = μ(E ∩ B) + ∫_{E \setminus B} g d\hat\lambda.
  let f_E : X → ℝ := (E ∩ W').indicator g
  have hf_E_eq : (E \ B).indicator g = f_E := by
    ext x
    by_cases hxW' : x ∈ W'
    · have hxB : x ∉ B := fun h ↦ hB_disj_U.notMem_of_mem_left h hxW'.1.1.1
      by_cases hxE : x ∈ E <;> simp [f_E, hxE, hxW', hxB]
    · simp [f_E, g, hxW']
  have hf_E_int_lam : Integrable f_E σ_lam.totalVariation :=
    hg_int_lam.indicator (hE.inter hW'_meas)
  have hf_E_int_rest : (σ_lam.restrict W').Integrable f_E := by
    rw [VectorMeasure.Integrable, ← SignedMeasure.totalVariation_eq_variation,
      totalVariation_restrict σ_lam hW'_meas]
    exact hf_E_int_lam.restrict
  have hint_lam_eq : baireSignedIntegral σ_lam ((E \ B).indicator g) = σ_μ (E ∩ W') := by
    rw [hf_E_eq, baireSignedIntegral_def]
    have hp_rest : (∫ x, f_E x ∂σ_lam.toJordanDecomposition.posPart) =
        ∫ x, f_E x ∂(SignedMeasure.toJordanDecomposition (σ_lam.restrict W')).posPart := by
      rw [toJordanDecomposition_restrict σ_lam hW'_meas]
      have hsupp : f_E = W'.indicator f_E := by
        ext x; by_cases hx : x ∈ W' <;> simp [f_E, hx]
      conv_lhs => rw [hsupp]
      exact integral_indicator hW'_meas
    have hn_rest : (∫ x, f_E x ∂σ_lam.toJordanDecomposition.negPart) =
        ∫ x, f_E x ∂(SignedMeasure.toJordanDecomposition (σ_lam.restrict W')).negPart := by
      rw [toJordanDecomposition_restrict σ_lam hW'_meas]
      have hsupp : f_E = W'.indicator f_E := by
        ext x; by_cases hx : x ∈ W' <;> simp [f_E, hx]
      conv_lhs => rw [hsupp]
      exact integral_indicator hW'_meas
    rw [hp_rest, hn_rest,
      ← VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart _ hf_E_int_rest,
      hσ_lam_restrict_W', VectorMeasure.integral_mul_withDensityᵥ hψ_int]
    have hprod_eq : (fun x ↦ f_E x * ψ_dens x) = (E ∩ W').indicator s_μ := by
      ext x
      by_cases hxEW : x ∈ E ∩ W'
      · have hc_ne : c ≠ 0 := hc_pos.ne'
        have hg_ne : g_t x ≠ 0 := hxEW.2.2
        simp only [f_E, g, ψ_dens, indicator_of_mem hxEW, indicator_of_mem hxEW.2]
        field_simp [hc_ne, hg_ne]
      · by_cases hxW : x ∈ W'
        · simp [f_E, hxEW]
        · simp [f_E, ψ_dens, hxEW, hxW]
    have hs_μ_int : Integrable s_μ ρ_μ :=
      Integrable.of_bound hs_μ_meas.aestronglyMeasurable 1
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, show s_μ x = hahnSign σ_μ x from rfl, hs_μ_abs x])
    rw [hprod_eq, integral_indicator (hE.inter hW'_meas),
      ← withDensityᵥ_apply hs_μ_int (hE.inter hW'_meas), hs_μ_wd]
  rw [hint_lam_eq]
  -- Split E into (E ∩ B), (E ∩ W'), (E ∩ (U \ W')), and (E \ (B ∪ U)).
  have hE_EU_zero : σ_μ (E \ (B ∪ U)) = 0 :=
    σ_μ.null_of_totalVariation_zero
      (measure_mono_null (fun _ hx ↦ hx.2) hρ_compl_BU)
  have hE_UW'_zero : σ_μ (E ∩ (U \ W')) = 0 :=
    σ_μ.null_of_totalVariation_zero
      (measure_mono_null inter_subset_right hρ_U_diff_W')
  have hW'_sub_U : W' ⊆ U := fun _ hx ↦ hx.1.1.1
  have hEU_split : σ_μ (E ∩ U) = σ_μ (E ∩ W') := by
    have heq : E ∩ U = (E ∩ W') ∪ (E ∩ (U \ W')) := by
      ext x
      simp only [mem_inter_iff, mem_union, Set.mem_sdiff]
      exact ⟨fun ⟨hxE, hxU⟩ ↦ by_cases (fun hxW : x ∈ W' ↦ Or.inl ⟨hxE, hxW⟩)
        fun hxW ↦ Or.inr ⟨hxE, hxU, hxW⟩,
        fun h ↦ h.elim (fun ⟨hxE, hxW⟩ ↦ ⟨hxE, hW'_sub_U hxW⟩) fun ⟨hxE, hxU, _⟩ ↦ ⟨hxE, hxU⟩⟩
    have hdisj : Disjoint (E ∩ W') (E ∩ (U \ W')) :=
      disjoint_left.mpr fun _ hx1 hx2 ↦ hx2.2.2 hx1.2
    rw [heq, VectorMeasure.of_union hdisj (hE.inter hW'_meas)
      (hE.inter (hU_meas.diff hW'_meas)), hE_UW'_zero, add_zero]
  rw [← hEU_split]
  have hE_split : E = ((E ∩ B) ∪ (E ∩ U)) ∪ (E \ (B ∪ U)) := by
    ext x
    simp only [mem_union, mem_inter_iff, Set.mem_sdiff]
    tauto
  have hdisj1 : Disjoint (E ∩ B) (E ∩ U) :=
    hB_disj_U.mono inter_subset_right inter_subset_right
  have hdisj2 : Disjoint ((E ∩ B) ∪ (E ∩ U)) (E \ (B ∪ U)) := by
    rw [disjoint_left]
    rintro x (⟨_, hxB⟩ | ⟨_, hxU⟩) ⟨_, hxnot⟩
    · exact hxnot (Or.inl hxB)
    · exact hxnot (Or.inr hxU)
  calc σ_μ E
      = σ_μ (((E ∩ B) ∪ (E ∩ U)) ∪ (E \ (B ∪ U))) := congrArg σ_μ hE_split
    _ = σ_μ ((E ∩ B) ∪ (E ∩ U)) + σ_μ (E \ (B ∪ U)) :=
        VectorMeasure.of_union hdisj2 ((hE.inter hB_meas).union (hE.inter hU_meas))
          (hE.diff (hB_meas.union hU_meas))
    _ = σ_μ (E ∩ B) + σ_μ (E ∩ U) := by
        rw [hE_EU_zero, add_zero,
          VectorMeasure.of_union hdisj1 (hE.inter hB_meas) (hE.inter hU_meas)]

/-- $Z_\sigma$ refinement of `thm_T_4`: the singular Baire carrier $B \subseteq X$ in the
Glicksberg–König–Seever decomposition can be chosen to be a $Z_\sigma$ set. -/
theorem thm_T_4_zSigma {N : Set (WeakSignedMeasure X)} (hN_ne : N.Nonempty)
    (hN_anal : IsAnalyticUsco N) (hN_star : SatisfiesStar N)
    (μ : WeakSignedMeasure X) :
    ∃ (g : X → ℝ) (Z : Set X) (ξ : WeakSignedMeasure N) (hξ : ξ ∈ probMeasures N)
      (hInt : @Integrable ℝ _ _ N (TauCeti.baire N)
        (fun ν : N ↦ @SignedMeasure.radonNorm X (TauCeti.baire X)
          (toSignedMeasureEquiv X ν.1))
        (nonnegToMeasure hξ.1)),
      let lamHat := baireMeasureBarycenter (nonnegToMeasure hξ.1) ⟨_, hInt, fun _ ↦ le_rfl⟩
      Measurable[TauCeti.baire X] g ∧
      IsZSigma Z ∧
      (∀ x ∈ Z, g x = 0) ∧
      @Integrable ℝ _ _ X (TauCeti.baire X) g
        (@SignedMeasure.totalVariation X (TauCeti.baire X)
          (toSignedMeasureEquiv X lamHat)) ∧
      (∀ ν ∈ N,
        (@SignedMeasure.totalVariation X (TauCeti.baire X)
          (toSignedMeasureEquiv X ν)) Z = 0) ∧
      ∀ E : Set X, MeasurableSet[TauCeti.baire X] E →
        (toSignedMeasureEquiv X μ) E =
          (toSignedMeasureEquiv X μ) (E ∩ Z) +
            baireSignedIntegral (toSignedMeasureEquiv X lamHat) ((E \ Z).indicator g) := by
  let _ : MeasurableSpace X := TauCeti.baire X
  obtain ⟨g, B, ξ, hξ, hInt, hg_meas, hB_meas, hg_B, hg_int, hN_B, hEq⟩ :=
    thm_T_4 hN_ne hN_anal hN_star μ
  obtain ⟨Z, hZB, hZ_zSigma, hμ_diff⟩ :=
    exists_zSigma_subset_null_diff (toSignedMeasureEquiv X μ).totalVariation hB_meas
  refine ⟨g, Z, ξ, hξ, hInt, hg_meas, hZ_zSigma, fun x hxZ ↦ hg_B x (hZB hxZ), hg_int,
    fun ν hν ↦ measure_mono_null hZB (hN_B ν hν), fun E hE ↦ ?_⟩
  have hZ_meas : MeasurableSet Z := hZ_zSigma.measurableSet_baire
  have hind_eq : (E \ Z).indicator g = (E \ B).indicator g := by
    ext x
    by_cases hxE : x ∈ E
    · by_cases hxB : x ∈ B
      · have hxEB : x ∉ E \ B := fun h ↦ h.2 hxB
        by_cases hxZ : x ∈ Z
        · have hxEZ : x ∉ E \ Z := fun h ↦ h.2 hxZ
          simp [hxEB, hxEZ]
        · have hxEZ : x ∈ E \ Z := ⟨hxE, hxZ⟩
          simp [hxEB, hxEZ, hg_B x hxB]
      · have hxZ : x ∉ Z := fun h ↦ hxB (hZB h)
        have hxEB : x ∈ E \ B := ⟨hxE, hxB⟩
        have hxEZ : x ∈ E \ Z := ⟨hxE, hxZ⟩
        simp [hxEB, hxEZ]
    · have hxEB : x ∉ E \ B := fun h ↦ hxE h.1
      have hxEZ : x ∉ E \ Z := fun h ↦ hxE h.1
      simp [hxEB, hxEZ]
  have hEB_eq_EZ : (toSignedMeasureEquiv X μ) (E ∩ B) = (toSignedMeasureEquiv X μ) (E ∩ Z) := by
    have hsplit : E ∩ B = (E ∩ Z) ∪ (E ∩ (B \ Z)) := by
      ext x
      simp only [mem_inter_iff, mem_union, Set.mem_sdiff]
      exact ⟨fun ⟨hxE, hxB⟩ ↦ by_cases (fun hxZ : x ∈ Z ↦ Or.inl ⟨hxE, hxZ⟩)
        fun hxZ ↦ Or.inr ⟨hxE, hxB, hxZ⟩,
        fun h ↦ h.elim (fun ⟨hxE, hxZ⟩ ↦ ⟨hxE, hZB hxZ⟩) fun ⟨hxE, hxB, _⟩ ↦ ⟨hxE, hxB⟩⟩
    have hdisj : Disjoint (E ∩ Z) (E ∩ (B \ Z)) :=
      disjoint_left.mpr fun _ hx1 hx2 ↦ hx2.2.2 hx1.2
    have hnull : (toSignedMeasureEquiv X μ) (E ∩ (B \ Z)) = 0 :=
      (toSignedMeasureEquiv X μ).null_of_totalVariation_zero
        (measure_mono_null inter_subset_right hμ_diff)
    rw [hsplit, VectorMeasure.of_union hdisj (hE.inter hZ_meas)
      (hE.inter (hB_meas.diff hZ_meas)), hnull, add_zero]
  rw [hind_eq, ← hEB_eq_EZ]
  exact hEq E hE

end GeneralDecomposition

end Papers.arxiv_2609_36306
