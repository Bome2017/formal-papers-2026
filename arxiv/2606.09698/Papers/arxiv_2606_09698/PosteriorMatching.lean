module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aolin Xu, "Optimal Feedback Communication
   with Information Maximization and Distortion Minimization", arXiv:2606.09698 (v1),
   https://arxiv.org/abs/2606.09698. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_09698.ConditionalMMSE

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Probability.Cdf

/-!
# Posterior Matching Optimality for Information Maximization and Distortion Minimization

This module formalizes Section 4's posterior matching construction, conditional posterior laws,
the permuted posterior matching encoder `\eqref{eq:enc_info_max_d_min}`,
the canonical posterior matching encoder `\eqref{eq:posterior_matching}`, and proof that posterior
matching belongs to the information-maximizing encoder class $\mathsf{\Phi}$ (`arXiv:2606.09698v1`)
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2606.09698».SatisfiesTheorem3Conditions`:
  the three Theorem 3 channel conditions (input identifiability, uniform capacity-achieving input,
  and compound-symmetric channel information matrix $\boldsymbol{K}$).
* `Papers.«arxiv-2606.09698».conditionalPosteriorLaw`:
  sequential conditional distribution $P_{W \mid Y^{t-1} = y^{t-1}}$ (`arXiv:2606.09698v1`, line
  375) and prefix-disintegration bridge `conditionalPosteriorLaw_eq_cond_map_prefix`.
* `Papers.«arxiv-2606.09698».permutedPosteriorMatchingStep`,
  `Papers.«arxiv-2606.09698».permutedPosteriorMatchingEncoder`,
  `Papers.«arxiv-2606.09698».posteriorMatchingStep`,
  `Papers.«arxiv-2606.09698».posteriorMatchingEncoder`:
  permuted and canonical posterior matching step and sequential feedback encoders.
* `Papers.«arxiv-2606.09698».permutedPosteriorMatching_mem_infoMaxEncoders`,
  `Papers.«arxiv-2606.09698».posteriorMatching_mem_infoMaxEncoders`:
  proof that permuted and canonical posterior matching belong to $\mathsf{\Phi}$ whenever $P_W$ is
  atomless and the uniform input distribution achieves channel capacity.

## Source correspondence

* `\eqref{eq:enc_info_max_d_min}`–`\eqref{eq:phi_info_max_d_min}` (`arXiv:2606.09698v1`, lines
  461–488): `permutedPosteriorMatchingStep`, `permutedPosteriorMatchingEncoder`,
  `permutedPosteriorMatching_mem_infoMaxEncoders`.
* `\eqref{eq:posterior_matching}` (`arXiv:2606.09698v1`, lines 491–495):
  `posteriorMatchingStep`, `posteriorMatchingEncoder`, `posteriorMatching_mem_infoMaxEncoders`.
-/

public section

open Filter Finset InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2606_09698

section PosteriorMatchingConstruction

/-- A finite-alphabet posterior matching channel satisfies the three hypotheses of Theorem 3:
1. input identifiability;
2. uniform capacity-achieving input distribution;
3. compound-symmetric channel information matrix $\boldsymbol{K}$. -/
def SatisfiesTheorem3Conditions {k l : ℕ} (κ : Kernel (Fin k) (Fin l)) : Prop :=
  IsInputIdentifiableChannel κ ∧
    IsCapacityAchieving κ (ProbabilityTheory.uniformOn (Set.univ : Set (Fin k))) ∧
    HasEqualDiagAndOffDiag (channelInfoMatrix κ
      (ProbabilityTheory.uniformOn (Set.univ : Set (Fin k))))

theorem satisfiesTheorem3Conditions_iff {k l : ℕ} {κ : Kernel (Fin k) (Fin l)} :
    SatisfiesTheorem3Conditions κ ↔
      IsInputIdentifiableChannel κ ∧
        IsCapacityAchieving κ (ProbabilityTheory.uniformOn (Set.univ : Set (Fin k))) ∧
        HasEqualDiagAndOffDiag (channelInfoMatrix κ
          (ProbabilityTheory.uniformOn (Set.univ : Set (Fin k)))) :=
  Iff.rfl

/-- Given a prior `μW : Measure ℝ`, a channel `κ : Kernel (Fin k) (Fin l)`, and causal encoder
prefix maps `(φ₀, …, φ_{m-1})`, the conditional distribution of `W` given `Y^{m} = y_prev`.
When `m = 0`, this is simply `μW`. -/
noncomputable def conditionalPosteriorLaw {k l : ℕ} (μW : Measure ℝ) (κ : Kernel (Fin k) (Fin l)) :
    (m : ℕ) → EncoderSeq ℝ (Fin k) (Fin l) m → (Fin m → Fin l) → Measure ℝ
  | 0, _, _ => μW
  | m + 1, φ_pref, y_prev =>
    let μ_prev := conditionalPosteriorLaw μW κ m (fun t ↦ φ_pref t.castSucc) (Fin.init y_prev)
    let ψ_last : ℝ → Fin k := fun w ↦ φ_pref (Fin.last m) (w, Fin.init y_prev)
    let y_last : Fin l := y_prev (Fin.last m)
    let w_meas : ℝ → ℝ≥0∞ := fun w ↦ κ (ψ_last w) {y_last}
    (μ_prev.withDensity w_meas)[|Set.univ]

/-- Step-$t$ permuted posterior matching map $\phi_{t, y^{t-1}}(w) =
\sigma(F_{\sigma^{-1}(X)}^{*-1}(F_{W \mid y^{t-1}}(w)))$ (`\eqref{eq:enc_info_max_d_min}`),
where $F_{\sigma^{-1}(X)}^{*-1}$ is `discreteInvCDF ((uniformOn univ).map σ.symm)`. -/
@[expose] noncomputable def permutedPosteriorMatchingStep {k : ℕ} [NeZero k]
    (σ : Equiv.Perm (Fin k)) (ν : Measure ℝ) (w : ℝ) : Fin k :=
  σ (discreteInvCDF ((ProbabilityTheory.uniformOn (Set.univ : Set (Fin k))).map σ.symm)
    (cdf ν w))

/-- Canonical step-$t$ posterior matching map (`\eqref{eq:posterior_matching}`, $\sigma =
\mathrm{id}$): $\phi_{t, y^{t-1}}(w) = F_X^{*-1}(F_{W \mid y^{t-1}}(w))$. -/
@[expose] noncomputable def posteriorMatchingStep {k : ℕ} [NeZero k] (ν : Measure ℝ) (w : ℝ) :
    Fin k :=
  permutedPosteriorMatchingStep (Equiv.refl (Fin k)) ν w

theorem permutedPosteriorMatchingStep_def {k : ℕ} [NeZero k]
    (σ : Equiv.Perm (Fin k)) (ν : Measure ℝ) (w : ℝ) :
    permutedPosteriorMatchingStep σ ν w =
      σ (discreteInvCDF ((ProbabilityTheory.uniformOn (Set.univ : Set (Fin k))).map σ.symm)
        (cdf ν w)) :=
  rfl

theorem measurable_permutedPosteriorMatchingStep {k : ℕ} [NeZero k]
    (σ : Equiv.Perm (Fin k)) (ν : Measure ℝ) :
    Measurable (permutedPosteriorMatchingStep σ ν) := by
  have h1 : Measurable (cdf ν) := (monotone_cdf ν).measurable
  have h2 : Measurable (discreteInvCDF
      ((ProbabilityTheory.uniformOn (Set.univ : Set (Fin k))).map σ.symm)) :=
    measurable_discreteInvCDF _
  exact (Measurable.of_discrete (f := σ)).comp (h2.comp h1)

theorem permutedPosteriorMatchingStep_eq_perm_discreteInvCDF_cdf {k : ℕ} [NeZero k]
    (σ : Equiv.Perm (Fin k)) (ν : Measure ℝ) (w : ℝ) :
    permutedPosteriorMatchingStep σ ν w =
      σ (discreteInvCDF (ProbabilityTheory.uniformOn (Set.univ : Set (Fin k))) (cdf ν w)) := by
  rw [permutedPosteriorMatchingStep_def, map_perm_uniformOn_univ σ.symm]

/-- Pushforward of an atomless probability law `ν` under `permutedPosteriorMatchingStep σ ν` is the
uniform distribution on `Fin k`! -/
theorem map_permutedPosteriorMatchingStep_of_noAtoms {k : ℕ} [NeZero k]
    (σ : Equiv.Perm (Fin k)) (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    ν.map (permutedPosteriorMatchingStep σ ν) =
      ProbabilityTheory.uniformOn (Set.univ : Set (Fin k)) := by
  let U : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let g : ℝ → Fin k := (⇑σ) ∘ discreteInvCDF
      ((ProbabilityTheory.uniformOn (Set.univ : Set (Fin k))).map σ.symm)
  have hg : Measurable g :=
    (Measurable.of_discrete (f := σ)).comp (measurable_discreteInvCDF _)
  have hcdf_map : ν.map (cdf ν) = U := Measure.cdf_map_eq_volume_restrict ν
  have hmap_comp : ν.map (permutedPosteriorMatchingStep σ ν) = U.map g := by
    have hcomp : permutedPosteriorMatchingStep σ ν = g ∘ cdf ν := rfl
    rw [hcomp, ← Measure.map_map hg (monotone_cdf ν).measurable, hcdf_map]
  rw [hmap_comp]
  refine Measure.ext_of_singleton fun j ↦ ?_
  rw [Measure.map_apply hg (MeasurableSet.singleton j)]
  have hpre_eq : g ⁻¹' {j} =
      {u : ℝ | σ (discreteInvCDF
        ((ProbabilityTheory.uniformOn (Set.univ : Set (Fin k))).map σ.symm) u) = j} := rfl
  rw [hpre_eq,
    measure_congr (preimage_perm_discreteInvCDF_uniformOn_ae_eq_contiguousPartition k σ j)]
  have hsub : contiguousPartition k σ j ⊆ Set.Icc (0 : ℝ) 1 :=
    (isUnitIntervalPartition_iff.1 (isUnitIntervalPartition_contiguousPartition k σ)).2.1 j
  rw [Measure.restrict_apply' measurableSet_Icc, Set.inter_eq_left.2 hsub]
  have hv := volume_real_contiguousPartition k σ j
  have hfin : volume (contiguousPartition k σ j) ≠ ⊤ :=
    ((measure_mono hsub).trans_lt (by simp)).ne
  rw [measureReal_def] at hv
  rw [← ENNReal.ofReal_toReal hfin, hv, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 (NeZero.pos k)),
    ProbabilityTheory.uniformOn_univ, Measure.count_singleton, Fintype.card_fin, one_div]
  simp

/-- Recursive construction of the permuted posterior matching encoder prefix up to horizon `m`,
returning both the causal encoder sequence `φ` and its step-wise conditional laws.
At step `m`, `φ m (w, y_prev) = permutedPosteriorMatchingStep (σ m y_prev) ν_{m, y_prev} w`
where `ν_{m, y_prev}` is the true conditional distribution of `W` given `Y^{m-1} = y_prev`. -/
noncomputable def permutedPosteriorMatchingRec {k l : ℕ} [NeZero k]
    (μW : Measure ℝ) (κ : Kernel (Fin k) (Fin l)) :
    (m : ℕ) → ((t : Fin m) → (Fin t.1 → Fin l) → Equiv.Perm (Fin k)) →
      EncoderSeq ℝ (Fin k) (Fin l) m
  | 0, _, t => Fin.elim0 t
  | m + 1, σ_seq, t =>
    let φ_prev := permutedPosteriorMatchingRec μW κ m (fun s ↦ σ_seq s.castSucc)
    Fin.lastCases
      (fun p : ℝ × (Fin m → Fin l) ↦
        permutedPosteriorMatchingStep (σ_seq (Fin.last m) p.2)
          (conditionalPosteriorLaw μW κ m φ_prev p.2) p.1)
      (fun s p ↦ φ_prev s p) t

/-- Permuted posterior matching encoder sequence (`\eqref{eq:enc_info_max_d_min}`) for a given
family of history-dependent permutations `(σ_t(y^{t-1}))_{t=1}^n`. -/
@[expose] noncomputable def permutedPosteriorMatchingEncoder {k l n : ℕ} [NeZero k]
    (μW : Measure ℝ) (κ : Kernel (Fin k) (Fin l))
    (σ_seq : (t : Fin n) → (Fin t.1 → Fin l) → Equiv.Perm (Fin k)) :
    EncoderSeq ℝ (Fin k) (Fin l) n :=
  permutedPosteriorMatchingRec μW κ n σ_seq

/-- Canonical posterior matching encoder sequence (`\eqref{eq:posterior_matching}`, identity
permutation at every step and history). -/
@[expose] noncomputable def posteriorMatchingEncoder {k l n : ℕ} [NeZero k]
    (μW : Measure ℝ) (κ : Kernel (Fin k) (Fin l)) :
    EncoderSeq ℝ (Fin k) (Fin l) n :=
  permutedPosteriorMatchingEncoder μW κ (fun _ _ ↦ Equiv.refl (Fin k))

theorem measurable_permutedPosteriorMatchingEncoder {k l n : ℕ} [NeZero k]
    (μW : Measure ℝ) (κ : Kernel (Fin k) (Fin l))
    (σ_seq : (t : Fin n) → (Fin t.1 → Fin l) → Equiv.Perm (Fin k)) :
    IsMeasurableEncoderSeq (permutedPosteriorMatchingEncoder μW κ σ_seq) := by
  have hrec : ∀ m (σ : (t : Fin m) → (Fin t.1 → Fin l) → Equiv.Perm (Fin k)) (t : Fin m),
      Measurable (permutedPosteriorMatchingRec μW κ m σ t) := by
    intro m
    induction m with
    | zero => intro _ t; exact Fin.elim0 t
    | succ m ih =>
      intro σ t
      dsimp [permutedPosteriorMatchingRec]
      refine Fin.lastCases ?_ (fun s ↦ ?_) t
      · simp only [Fin.lastCases_last]
        have hstep : ∀ y : Fin m → Fin l, Measurable fun w : ℝ ↦
            permutedPosteriorMatchingStep (σ (Fin.last m) y)
              (conditionalPosteriorLaw μW κ m
                (permutedPosteriorMatchingRec μW κ m fun s ↦ σ s.castSucc) y) w :=
          fun y ↦ measurable_permutedPosteriorMatchingStep _ _
        intro S hS
        have hpre : (fun p : ℝ × (Fin m → Fin l) ↦
            permutedPosteriorMatchingStep (σ (Fin.last m) p.2)
              (conditionalPosteriorLaw μW κ m
                (permutedPosteriorMatchingRec μW κ m fun s ↦ σ s.castSucc) p.2) p.1) ⁻¹' S =
            ⋃ y : Fin m → Fin l,
              ((fun w : ℝ ↦ permutedPosteriorMatchingStep (σ (Fin.last m) y)
                (conditionalPosteriorLaw μW κ m
                  (permutedPosteriorMatchingRec μW κ m fun s ↦ σ s.castSucc) y) w) ⁻¹' S) ×ˢ
              ({y} : Set (Fin m → Fin l)) := by
          ext ⟨w, y⟩
          simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
          exact ⟨fun h ↦ ⟨y, h, rfl⟩, fun ⟨y', h, hy⟩ ↦ hy ▸ h⟩
        rw [hpre]
        exact MeasurableSet.iUnion fun y ↦ (hstep y hS).prod (MeasurableSet.singleton y)
      · simp only [Fin.lastCases_castSucc]
        exact ih (fun s ↦ σ s.castSucc) s
  exact isMeasurableEncoderSeq_iff.2 (hrec n σ_seq)

theorem measurable_posteriorMatchingEncoder {k l n : ℕ} [NeZero k]
    (μW : Measure ℝ) (κ : Kernel (Fin k) (Fin l)) :
    IsMeasurableEncoderSeq (posteriorMatchingEncoder (n := n) μW κ) :=
  measurable_permutedPosteriorMatchingEncoder μW κ _

end PosteriorMatchingConstruction

section ConditionalPosteriorProperties

private lemma conditionalPosteriorLaw_zero {k l : ℕ} (μW : Measure ℝ)
    (κ : Kernel (Fin k) (Fin l)) (φ : EncoderSeq ℝ (Fin k) (Fin l) 0) (y : Fin 0 → Fin l) :
    conditionalPosteriorLaw μW κ 0 φ y = μW := rfl

private lemma conditionalPosteriorLaw_succ {k l m : ℕ} (μW : Measure ℝ)
    (κ : Kernel (Fin k) (Fin l)) (φ : EncoderSeq ℝ (Fin k) (Fin l) (m + 1))
    (y : Fin (m + 1) → Fin l) :
    conditionalPosteriorLaw μW κ (m + 1) φ y =
      ((conditionalPosteriorLaw μW κ m (fun t ↦ φ t.castSucc) (Fin.init y)).withDensity
        fun w ↦ κ (φ (Fin.last m) (w, Fin.init y)) {y (Fin.last m)})[|Set.univ] := rfl

/-- Restriction of an $n$-step causal encoder sequence $\varphi$ to its first $m \le n$ steps. -/
@[expose] def prefixEncoder {W' X' Y' : Type*} {n : ℕ} (φ : EncoderSeq W' X' Y' n)
    (m : ℕ) (hm : m ≤ n) : EncoderSeq W' X' Y' m :=
  fun s p ↦ φ (Fin.castLE hm s) p

theorem prefixEncoder_def {W' X' Y' : Type*} {n : ℕ} (φ : EncoderSeq W' X' Y' n)
    (m : ℕ) (hm : m ≤ n) :
    prefixEncoder φ m hm = fun s p ↦ φ (Fin.castLE hm s) p :=
  rfl

theorem isMeasurableEncoderSeq_prefixEncoder {W' X' Y' : Type*}
    [MeasurableSpace W'] [MeasurableSpace X'] [MeasurableSpace Y']
    {n : ℕ} {φ : EncoderSeq W' X' Y' n} (hφ : IsMeasurableEncoderSeq φ)
    {m : ℕ} (hm : m ≤ n) :
    IsMeasurableEncoderSeq (prefixEncoder φ m hm) :=
  isMeasurableEncoderSeq_iff.2 fun s ↦ isMeasurableEncoderSeq_iff.1 hφ (Fin.castLE hm s)

theorem feedbackMeasure_map_prefixTake {W' X' Y' : Type*}
    [MeasurableSpace W'] [MeasurableSpace X'] [MeasurableSpace Y']
    (μW : Measure W') [IsProbabilityMeasure μW] (κ : Kernel X' Y') [IsMarkovKernel κ]
    {n : ℕ} (φ : EncoderSeq W' X' Y' n) (hφ : IsMeasurableEncoderSeq φ)
    (m : ℕ) (hm : m ≤ n) :
    (feedbackMeasure μW κ φ hφ).map
        (fun ω : W' × (Fin n → X') × (Fin n → Y') ↦
          (ω.1, prefixTake m hm ω.2.1, prefixTake m hm ω.2.2)) =
      feedbackMeasure μW κ (prefixEncoder φ m hm)
        (isMeasurableEncoderSeq_prefixEncoder hφ hm) := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
    have hmap : (fun ω : W' × (Fin 0 → X') × (Fin 0 → Y') ↦
        (ω.1, prefixTake 0 le_rfl ω.2.1, prefixTake 0 le_rfl ω.2.2)) = id := by
      ext ω i
      · rfl
      · exact Fin.elim0 i
      · exact Fin.elim0 i
    have hφ0 : prefixEncoder φ 0 hm = φ := funext fun t ↦ Fin.elim0 t
    have hcongr := Measure.map_id (μ := feedbackMeasure μW κ φ hφ)
    rw [hmap, Measure.map_id]
    congr 1
  | succ k ih =>
    rcases eq_or_lt_of_le hm with rfl | hlt
    · have hmap : (fun ω : W' × (Fin (k + 1) → X') × (Fin (k + 1) → Y') ↦
          (ω.1, prefixTake (k + 1) le_rfl ω.2.1, prefixTake (k + 1) le_rfl ω.2.2)) = id := by
        ext ω i <;> rfl
      have hφk : prefixEncoder φ (k + 1) le_rfl = φ := rfl
      rw [hmap, Measure.map_id]
      congr 1
    · have hm' : m ≤ k := Nat.lt_succ_iff.1 hlt
      let initProj : W' × (Fin (k + 1) → X') × (Fin (k + 1) → Y') →
          W' × (Fin k → X') × (Fin k → Y') := fun ω ↦ (ω.1, Fin.init ω.2.1, Fin.init ω.2.2)
      let takeProj : W' × (Fin k → X') × (Fin k → Y') →
          W' × (Fin m → X') × (Fin m → Y') :=
        fun q ↦ (q.1, prefixTake m hm' q.2.1, prefixTake m hm' q.2.2)
      have hinit_meas : Measurable initProj :=
        measurable_fst.prodMk
          ((measurable_pi_iff.2 fun s : Fin k ↦ (measurable_pi_apply s.castSucc).comp
            (measurable_fst.comp measurable_snd)).prodMk
           (measurable_pi_iff.2 fun s : Fin k ↦ (measurable_pi_apply s.castSucc).comp
            (measurable_snd.comp measurable_snd)))
      have htake_meas : Measurable takeProj :=
        measurable_fst.prodMk
          (((measurable_prefixTake m hm').comp (measurable_fst.comp measurable_snd)).prodMk
           ((measurable_prefixTake m hm').comp (measurable_snd.comp measurable_snd)))
      have hcomp : takeProj ∘ initProj =
          fun ω : W' × (Fin (k + 1) → X') × (Fin (k + 1) → Y') ↦
            (ω.1, prefixTake m hm ω.2.1, prefixTake m hm ω.2.2) := by
        ext ω i <;> rfl
      rw [← hcomp, ← Measure.map_map htake_meas hinit_meas,
        feedbackMeasure_map_castSucc μW κ k φ hφ]
      have ih' := ih (fun t ↦ φ t.castSucc) hφ.castSucc hm'
      have hφ_eq : prefixEncoder (fun t : Fin k ↦ φ t.castSucc) m hm' = prefixEncoder φ m hm := rfl
      convert ih' using 2; exact hφ_eq.symm

private lemma cond_smul_univ {α : Type*} [MeasurableSpace α] (ν : Measure α)
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc_top : c ≠ ∞) :
    (c • ν)[|Set.univ] = ν[|Set.univ] := by
  ext S hS
  rw [cond_apply MeasurableSet.univ _ S, cond_apply MeasurableSet.univ _ S]
  simp only [Set.univ_inter, smul_apply, smul_eq_mul,
    ENNReal.mul_inv (Or.inl hc0) (Or.inl hc_top)]
  calc c⁻¹ * (ν Set.univ)⁻¹ * (c * ν S)
      = (c⁻¹ * c) * ((ν Set.univ)⁻¹ * ν S) := by ring
    _ = (ν Set.univ)⁻¹ * ν S := by rw [ENNReal.inv_mul_cancel hc0 hc_top, one_mul]

private lemma withDensity_smul_measure_left {α : Type*} [MeasurableSpace α]
    (c : ℝ≥0∞) (ν : Measure α) (f : α → ℝ≥0∞) :
    (c • ν).withDensity f = c • (ν.withDensity f) := by
  ext S hS
  rw [withDensity_apply f hS, smul_apply, withDensity_apply f hS,
    Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]

private lemma cond_map_fst_withDensity_eq {k l m : ℕ} (μW : Measure ℝ)
    [IsProbabilityMeasure μW] (κ : Kernel (Fin k) (Fin l)) [IsMarkovKernel κ]
    (φ : EncoderSeq ℝ (Fin k) (Fin l) (m + 1)) (hφ : IsMeasurableEncoderSeq φ)
    (y : Fin (m + 1) → Fin l)
    (hy_pos : feedbackMeasure μW κ φ hφ {ω | ω.2.2 = y} ≠ 0) :
    let P_init := feedbackMeasure μW κ (fun t ↦ φ t.castSucc) hφ.castSucc
    let P_full := feedbackMeasure μW κ φ hφ
    let A_init : Set (ℝ × (Fin m → Fin k) × (Fin m → Fin l)) := {q | q.2.2 = Fin.init y}
    let A_full : Set (ℝ × (Fin (m + 1) → Fin k) × (Fin (m + 1) → Fin l)) := {ω | ω.2.2 = y}
    let w_last : ℝ → ℝ≥0∞ := fun w ↦ κ (φ (Fin.last m) (w, Fin.init y)) {y (Fin.last m)}
    P_init A_init ≠ 0 ∧
      ((P_full[|A_full]).map Prod.fst) =
        ((((P_init[|A_init]).map Prod.fst)).withDensity w_last)[|Set.univ] := by
  intro P_init P_full A_init A_full w_last
  have hP_init_prob : IsProbabilityMeasure P_init :=
    isProbabilityMeasure_feedbackMeasure μW κ (fun t ↦ φ t.castSucc) hφ.castSucc
  have hP_full_prob : IsProbabilityMeasure P_full :=
    isProbabilityMeasure_feedbackMeasure μW κ φ hφ
  have hA_full_meas : MeasurableSet A_full :=
    (measurable_snd.comp measurable_snd) (MeasurableSet.singleton y)
  have hA_init_meas : MeasurableSet A_init :=
    (measurable_snd.comp measurable_snd) (MeasurableSet.singleton (Fin.init y))
  have hinit_meas : Measurable
      (fun ω : ℝ × (Fin (m + 1) → Fin k) × (Fin (m + 1) → Fin l) ↦ Fin.init ω.2.2) :=
    measurable_pi_iff.2 fun s : Fin m ↦
      (measurable_pi_apply s.castSucc).comp (measurable_snd.comp measurable_snd)
  have hA_full_eq : ∀ {S : Set ℝ},
      {ω : ℝ × (Fin (m + 1) → Fin k) × (Fin (m + 1) → Fin l) |
          ω.1 ∈ S ∧ Fin.init ω.2.2 ∈ ({Fin.init y} : Set (Fin m → Fin l)) ∧
          ω.2.2 (Fin.last m) ∈ ({y (Fin.last m)} : Set (Fin l))} =
        A_full ∩ Prod.fst ⁻¹' S := by
    intro S
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_preimage,
      A_full]
    constructor
    · rintro ⟨hS, h1, h2⟩
      refine ⟨?_, hS⟩
      funext i
      exact Fin.lastCases h2 (fun s ↦ congrFun h1 s) i
    · rintro ⟨hy, hS⟩
      refine ⟨hS, ?_, ?_⟩
      · funext s; exact congrFun hy s.castSucc
      · exact congrFun hy (Fin.last m)
  have hS_step : ∀ {S : Set ℝ}, MeasurableSet S →
      P_full (A_full ∩ Prod.fst ⁻¹' S) =
        (((P_init.restrict A_init).map Prod.fst).withDensity w_last) S := by
    intro S hS
    rw [← hA_full_eq]
    rw [feedbackMeasure_last_apply_prod μW κ m φ hφ hS
      (MeasurableSet.singleton (Fin.init y)) (MeasurableSet.singleton (y (Fin.last m)))]
    change ∫⁻ q in {q : ℝ × (Fin m → Fin k) × (Fin m → Fin l) |
        q.1 ∈ S ∧ q.2.2 = Fin.init y},
        κ (φ (Fin.last m) (q.1, q.2.2)) {y (Fin.last m)} ∂P_init = _
    have hset_eq : {q : ℝ × (Fin m → Fin k) × (Fin m → Fin l) |
        q.1 ∈ S ∧ q.2.2 = Fin.init y} = (Prod.fst ⁻¹' S) ∩ A_init := by
      ext q; simp [A_init]
    have hw_meas : Measurable w_last :=
      (Kernel.measurable_coe κ (MeasurableSet.singleton (y (Fin.last m)))).comp
        ((isMeasurableEncoderSeq_iff.1 hφ (Fin.last m)).comp
          (measurable_id.prodMk measurable_const))
    have hcongr_on : Set.EqOn
        (fun q : ℝ × (Fin m → Fin k) × (Fin m → Fin l) ↦
          κ (φ (Fin.last m) (q.1, q.2.2)) {y (Fin.last m)})
        (w_last ∘ Prod.fst) ((Prod.fst ⁻¹' S) ∩ A_init) := by
      intro q hq
      have hq2 : q.2.2 = Fin.init y := hq.2
      change κ (φ (Fin.last m) (q.1, q.2.2)) {y (Fin.last m)} =
        κ (φ (Fin.last m) (q.1, Fin.init y)) {y (Fin.last m)}
      rw [hq2]
    rw [hset_eq, setLIntegral_congr_fun ((hS.preimage measurable_fst).inter hA_init_meas) hcongr_on,
      ← Measure.restrict_restrict (hS.preimage measurable_fst)]
    change ∫⁻ q in Prod.fst ⁻¹' S, w_last (Prod.fst q) ∂(P_init.restrict A_init) = _
    rw [← setLIntegral_map hS hw_meas measurable_fst, ← withDensity_apply w_last hS]
  have hP_init_pos : P_init A_init ≠ 0 := by
    intro h0
    have huniv := hS_step MeasurableSet.univ
    have hres0 : P_init.restrict A_init = 0 := Measure.restrict_eq_zero.mpr h0
    rw [Set.preimage_univ, Set.inter_univ, hres0, Measure.map_zero, withDensity_zero_left] at huniv
    exact hy_pos huniv
  refine ⟨hP_init_pos, ?_⟩
  ext S hS
  rw [Measure.map_apply measurable_fst hS, cond_apply hA_full_meas _ (Prod.fst ⁻¹' S),
    hS_step hS]
  have huniv_eq : P_full A_full =
      (((P_init.restrict A_init).map Prod.fst).withDensity w_last) Set.univ := by
    simpa [Set.preimage_univ, Set.inter_univ] using hS_step MeasurableSet.univ
  have hscale : (P_init[|A_init]).map Prod.fst =
      (P_init A_init)⁻¹ • ((P_init.restrict A_init).map Prod.fst) := by
    ext T hT
    rw [Measure.map_apply measurable_fst hT, smul_apply, Measure.map_apply measurable_fst hT,
      cond_apply hA_init_meas P_init (Prod.fst ⁻¹' T), Measure.restrict_apply
      (hT.preimage measurable_fst), smul_eq_mul, Set.inter_comm]
  rw [hscale, withDensity_smul_measure_left,
    cond_smul_univ _ (ENNReal.inv_ne_zero.mpr (measure_ne_top P_init A_init))
      (ENNReal.inv_ne_top.mpr hP_init_pos),
    cond_apply MeasurableSet.univ _ S, Set.univ_inter, huniv_eq]

private lemma conditionalPosteriorLaw_eq_cond_map {k l m : ℕ} (μW : Measure ℝ)
    [IsProbabilityMeasure μW] (κ : Kernel (Fin k) (Fin l)) [IsMarkovKernel κ]
    (φ : EncoderSeq ℝ (Fin k) (Fin l) m) (hφ : IsMeasurableEncoderSeq φ)
    (y : Fin m → Fin l)
    (hy_pos : feedbackMeasure μW κ φ hφ {ω | ω.2.2 = y} ≠ 0) :
    conditionalPosteriorLaw μW κ m φ y =
      ((feedbackMeasure μW κ φ hφ)[|{ω | ω.2.2 = y}]).map Prod.fst := by
  induction m with
  | zero =>
    have hA_univ : {ω : ℝ × (Fin 0 → Fin k) × (Fin 0 → Fin l) | ω.2.2 = y} = Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      funext i; exact Fin.elim0 i
    rw [conditionalPosteriorLaw_zero, hA_univ, cond_univ, feedbackMeasure_map_source]
  | succ m ih =>
    obtain ⟨hinit_pos, hstep⟩ := cond_map_fst_withDensity_eq μW κ φ hφ y hy_pos
    rw [conditionalPosteriorLaw_succ, ih (fun t ↦ φ t.castSucc) hφ.castSucc (Fin.init y) hinit_pos,
      ← hstep]

theorem conditionalPosteriorLaw_eq_cond_map_prefix {k l n : ℕ} (μW : Measure ℝ)
    [IsProbabilityMeasure μW] (κ : Kernel (Fin k) (Fin l)) [IsMarkovKernel κ]
    (φ : EncoderSeq ℝ (Fin k) (Fin l) n) (hφ : IsMeasurableEncoderSeq φ)
    (t : Fin n) (y_prev : Fin t.1 → Fin l)
    (hy_pos : feedbackMeasure μW κ φ hφ
      (outputPrefix (fun i ω ↦ ω.2.2 i) t ⁻¹' {y_prev}) ≠ 0) :
    conditionalPosteriorLaw μW κ t.1 (prefixEncoder φ t.1 t.2.le) y_prev =
      ((feedbackMeasure μW κ φ hφ)[|outputPrefix (fun i ω ↦ ω.2.2 i) t ⁻¹' {y_prev}]).map
        Prod.fst := by
  let P := feedbackMeasure μW κ φ hφ
  let proj : ℝ × (Fin n → Fin k) × (Fin n → Fin l) →
      ℝ × (Fin t.1 → Fin k) × (Fin t.1 → Fin l) :=
    fun ω ↦ (ω.1, prefixTake t.1 t.2.le ω.2.1, prefixTake t.1 t.2.le ω.2.2)
  have hproj_meas : Measurable proj :=
    measurable_fst.prodMk
      (((measurable_prefixTake t.1 t.2.le).comp (measurable_fst.comp measurable_snd)).prodMk
       ((measurable_prefixTake t.1 t.2.le).comp (measurable_snd.comp measurable_snd)))
  have hmap_proj : P.map proj =
      feedbackMeasure μW κ (prefixEncoder φ t.1 t.2.le)
        (isMeasurableEncoderSeq_prefixEncoder hφ t.2.le) :=
    feedbackMeasure_map_prefixTake μW κ φ hφ t.1 t.2.le
  let A_n : Set (ℝ × (Fin n → Fin k) × (Fin n → Fin l)) :=
    outputPrefix (fun i ω ↦ ω.2.2 i) t ⁻¹' {y_prev}
  let A_t : Set (ℝ × (Fin t.1 → Fin k) × (Fin t.1 → Fin l)) := {q | q.2.2 = y_prev}
  have hA_t_meas : MeasurableSet A_t :=
    (measurable_snd.comp measurable_snd) (MeasurableSet.singleton y_prev)
  have hpre_A : proj ⁻¹' A_t = A_n := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff, A_t, A_n, proj]
    exact Iff.rfl
  have hP_t_pos : feedbackMeasure μW κ (prefixEncoder φ t.1 t.2.le)
      (isMeasurableEncoderSeq_prefixEncoder hφ t.2.le) A_t ≠ 0 := by
    rw [← hmap_proj, Measure.map_apply hproj_meas hA_t_meas, hpre_A]
    exact hy_pos
  rw [conditionalPosteriorLaw_eq_cond_map μW κ (prefixEncoder φ t.1 t.2.le)
    (isMeasurableEncoderSeq_prefixEncoder hφ t.2.le) y_prev hP_t_pos]
  ext S hS
  have hA_n_meas : MeasurableSet A_n := hpre_A ▸ hA_t_meas.preimage hproj_meas
  rw [Measure.map_apply measurable_fst hS, Measure.map_apply measurable_fst hS,
    cond_apply hA_t_meas _ (Prod.fst ⁻¹' S), cond_apply hA_n_meas _ (Prod.fst ⁻¹' S),
    ← hmap_proj, Measure.map_apply hproj_meas hA_t_meas,
    Measure.map_apply hproj_meas (hA_t_meas.inter (hS.preimage measurable_fst)),
    Set.preimage_inter, hpre_A]
  rfl

theorem nullSingletonClass_cond_map_fst {W' X' Y' : Type*}
    [MeasurableSpace W'] [MeasurableSingletonClass W'] [MeasurableSpace X'] [MeasurableSpace Y']
    (μW : Measure W') [IsProbabilityMeasure μW] [NullSingletonClass μW]
    (κ : Kernel X' Y') [IsMarkovKernel κ] {n : ℕ}
    (φ : EncoderSeq W' X' Y' n) (hφ : IsMeasurableEncoderSeq φ)
    {A : Set (W' × (Fin n → X') × (Fin n → Y'))} (hA : MeasurableSet A) :
    NullSingletonClass (((feedbackMeasure μW κ φ hφ)[|A]).map Prod.fst) := by
  refine ⟨fun w ↦ ?_⟩
  rw [Measure.map_apply measurable_fst (MeasurableSet.singleton w)]
  by_cases hA0 : feedbackMeasure μW κ φ hφ A = 0
  · simp [ProbabilityTheory.cond, hA0, Measure.restrict_eq_zero.mpr hA0]
  · rw [cond_apply hA _ (Prod.fst ⁻¹' {w})]
    have hle : feedbackMeasure μW κ φ hφ (A ∩ Prod.fst ⁻¹' {w}) ≤ μW {w} := by
      calc feedbackMeasure μW κ φ hφ (A ∩ Prod.fst ⁻¹' {w})
          ≤ feedbackMeasure μW κ φ hφ (Prod.fst ⁻¹' {w}) :=
            measure_mono Set.inter_subset_right
        _ = ((feedbackMeasure μW κ φ hφ).map Prod.fst) {w} :=
            (Measure.map_apply measurable_fst (MeasurableSet.singleton w)).symm
        _ = μW {w} := by rw [feedbackMeasure_map_source]
    rw [measure_singleton w, nonpos_iff_eq_zero] at hle
    rw [hle, mul_zero]

private lemma permutedPosteriorMatchingRec_castSucc {k l m : ℕ} [NeZero k]
    (μW : Measure ℝ) (κ : Kernel (Fin k) (Fin l))
    (σ_seq : (t : Fin (m + 1)) → (Fin t.1 → Fin l) → Equiv.Perm (Fin k))
    (s : Fin m) (p : ℝ × (Fin s.1 → Fin l)) :
    permutedPosteriorMatchingRec μW κ (m + 1) σ_seq s.castSucc p =
      permutedPosteriorMatchingRec μW κ m (fun u ↦ σ_seq u.castSucc) s p := by
  dsimp [permutedPosteriorMatchingRec]
  simp only [Fin.lastCases_castSucc]

private lemma prefixEncoder_permutedPosteriorMatchingRec {k l : ℕ} [NeZero k]
    (μW : Measure ℝ) (κ : Kernel (Fin k) (Fin l)) (n : ℕ)
    (σ_seq : (t : Fin n) → (Fin t.1 → Fin l) → Equiv.Perm (Fin k))
    (m : ℕ) (hm : m ≤ n) :
    prefixEncoder (permutedPosteriorMatchingRec μW κ n σ_seq) m hm =
      permutedPosteriorMatchingRec μW κ m
        (fun s ↦ σ_seq (Fin.castLE hm s)) := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
    funext t; exact Fin.elim0 t
  | succ r ih =>
    rcases eq_or_lt_of_le hm with rfl | hlt
    · rfl
    · have hm' : m ≤ r := Nat.lt_succ_iff.1 hlt
      have hpre : prefixEncoder (permutedPosteriorMatchingRec μW κ (r + 1) σ_seq) m hm =
          prefixEncoder (permutedPosteriorMatchingRec μW κ r (fun s ↦ σ_seq s.castSucc)) m hm' := by
        funext s p
        exact permutedPosteriorMatchingRec_castSucc μW κ σ_seq (Fin.castLE hm' s) p
      rw [hpre, ih (fun s ↦ σ_seq s.castSucc) hm']
      rfl

end ConditionalPosteriorProperties

section Theorem3InfoMaxAndOptimality

theorem indepFun_and_map_of_cond_map_uniform {k l n : ℕ} [NeZero k]
    (μW : Measure ℝ) [IsProbabilityMeasure μW] [NullSingletonClass μW]
    (κ : Kernel (Fin k) (Fin l)) [IsMarkovKernel κ]
    (φ : EncoderSeq ℝ (Fin k) (Fin l) n) (hφ : IsMeasurableEncoderSeq φ)
    (t : Fin n)
    (hstep_perm : ∀ y_prev : Fin t.1 → Fin l,
      feedbackMeasure μW κ φ hφ (outputPrefix (fun i ω ↦ ω.2.2 i) t ⁻¹' {y_prev}) ≠ 0 →
        ∃ σ : Equiv.Perm (Fin k),
          stepEncoder φ t y_prev =ᵐ[((feedbackMeasure μW κ φ hφ)[|
            outputPrefix (fun i ω ↦ ω.2.2 i) t ⁻¹' {y_prev}]).map Prod.fst]
          permutedPosteriorMatchingStep σ
            (((feedbackMeasure μW κ φ hφ)[|
              outputPrefix (fun i ω ↦ ω.2.2 i) t ⁻¹' {y_prev}]).map Prod.fst)) :
    let P := feedbackMeasure μW κ φ hφ
    (P.map (fun ω ↦ ω.2.1 t) = ProbabilityTheory.uniformOn (Set.univ : Set (Fin k))) ∧
      ((fun ω ↦ ω.2.1 t) ⟂ᵢ[P] outputPrefix (fun i ω ↦ ω.2.2 i) t) := by
  classical
  intro P
  let Y : Fin n → ℝ × (Fin n → Fin k) × (Fin n → Fin l) → Fin l := fun i ω ↦ ω.2.2 i
  let X_t : ℝ × (Fin n → Fin k) × (Fin n → Fin l) → Fin k := fun ω ↦ ω.2.1 t
  let unif : Measure (Fin k) := ProbabilityTheory.uniformOn (Set.univ : Set (Fin k))
  have hP_prob : IsProbabilityMeasure P := isProbabilityMeasure_feedbackMeasure μW κ φ hφ
  have hdet := isDeterministicFeedbackProcess_iff.1
    (isDeterministicFeedbackProcess_feedbackMeasure μW κ φ hφ)
  have hX_ae := hdet.2.2 t
  have hY_meas : ∀ i : Fin n, Measurable (Y i) :=
    fun i ↦ (measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)
  have hX_meas : Measurable X_t :=
    (measurable_pi_apply t).comp (measurable_fst.comp measurable_snd)
  have hpref_meas : Measurable (outputPrefix Y t) := measurable_outputPrefix hY_meas t
  have hfiber_law : ∀ y_prev : Fin t.1 → Fin l,
      P (outputPrefix Y t ⁻¹' {y_prev}) ≠ 0 →
        (P[|outputPrefix Y t ⁻¹' {y_prev}]).map X_t = unif := by
    intro y_prev hy_pos
    let A := outputPrefix Y t ⁻¹' {y_prev}
    have hA : MeasurableSet A := hpref_meas (MeasurableSet.singleton y_prev)
    have hprob_cond : IsProbabilityMeasure (P[|A]) := cond_isProbabilityMeasure hy_pos
    have hprob_fst : IsProbabilityMeasure ((P[|A]).map Prod.fst) :=
      (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
    have hnull_fst : NullSingletonClass ((P[|A]).map Prod.fst) :=
      nullSingletonClass_cond_map_fst μW κ φ hφ hA
    obtain ⟨σ, hσ_ae⟩ := hstep_perm y_prev hy_pos
    have hae_X : X_t =ᵐ[P[|A]] fun ω ↦ stepEncoder φ t y_prev ω.1 := by
      have hae_res : X_t =ᵐ[P.restrict A] fun ω ↦ stepEncoder φ t y_prev ω.1 := by
        change ∀ᵐ ω ∂P.restrict A, X_t ω = stepEncoder φ t y_prev ω.1
        rw [ae_restrict_iff' hA]
        filter_upwards [hX_ae] with ω hω hωA
        have hy : outputPrefix Y t ω = y_prev := hωA
        change X_t ω = φ t (ω.1, y_prev)
        rw [← hy]; exact hω
      exact Filter.Eventually.filter_mono (Measure.ae_smul_measure_le _) hae_res
    rw [Measure.map_congr hae_X]
    change ((P[|A]).map (stepEncoder φ t y_prev ∘ Prod.fst)) = unif
    rw [← Measure.map_map (measurable_stepEncoder (isMeasurableEncoderSeq_iff.1 hφ t) y_prev)
      measurable_fst, Measure.map_congr hσ_ae]
    exact map_permutedPosteriorMatchingStep_of_noAtoms σ ((P[|A]).map Prod.fst)
  have hrect : ∀ (S : Set (Fin k)) (T : Set (Fin t.1 → Fin l)),
      P (X_t ⁻¹' S ∩ outputPrefix Y t ⁻¹' T) = unif S * P (outputPrefix Y t ⁻¹' T) := by
    intro S T
    let T_fin : Finset (Fin t.1 → Fin l) := Finset.univ.filter (fun y ↦ y ∈ T)
    have hT_eq : outputPrefix Y t ⁻¹' T =
        ⋃ y ∈ T_fin, outputPrefix Y t ⁻¹' {y} := by
      ext ω; simp [T_fin]
    have hdisj_pre : ∀ y₁ y₂ : Fin t.1 → Fin l, y₁ ≠ y₂ →
        Disjoint (outputPrefix Y t ⁻¹' {y₁}) (outputPrefix Y t ⁻¹' {y₂}) := fun y₁ y₂ hne ↦
      Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.symm.trans h2)
    have hlhs_disj : ∀ y₁ y₂ : Fin t.1 → Fin l, y₁ ≠ y₂ →
        Disjoint (X_t ⁻¹' S ∩ outputPrefix Y t ⁻¹' {y₁})
          (X_t ⁻¹' S ∩ outputPrefix Y t ⁻¹' {y₂}) := fun y₁ y₂ hne ↦
      (hdisj_pre y₁ y₂ hne).mono Set.inter_subset_right Set.inter_subset_right
    have hlhs_union : X_t ⁻¹' S ∩ outputPrefix Y t ⁻¹' T =
        ⋃ y ∈ T_fin, X_t ⁻¹' S ∩ outputPrefix Y t ⁻¹' {y} := by
      rw [hT_eq, Set.inter_iUnion₂]
    rw [hlhs_union, measure_biUnion_finset (fun _ _ _ _ hne ↦ hlhs_disj _ _ hne)
      (fun y _ ↦ (hX_meas (MeasurableSet.of_discrete)).inter
        (hpref_meas (MeasurableSet.singleton y)))]
    conv_rhs =>
      rw [hT_eq, measure_biUnion_finset (fun _ _ _ _ hne ↦ hdisj_pre _ _ hne)
        (fun y _ ↦ hpref_meas (MeasurableSet.singleton y)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy0 : P (outputPrefix Y t ⁻¹' {y}) = 0
    · have hsub0 : P (X_t ⁻¹' S ∩ outputPrefix Y t ⁻¹' {y}) = 0 :=
        measure_mono_null Set.inter_subset_right hy0
      rw [hsub0, hy0, mul_zero]
    · have hcond_y := congrArg (fun m : Measure (Fin k) ↦ m S) (hfiber_law y hy0)
      rw [Measure.map_apply hX_meas (MeasurableSet.of_discrete),
        cond_apply (hpref_meas (MeasurableSet.singleton y)) P (X_t ⁻¹' S)] at hcond_y
      rw [Set.inter_comm (X_t ⁻¹' S)]
      have hmul := congrArg (fun r : ℝ≥0∞ ↦ P (outputPrefix Y t ⁻¹' {y}) * r) hcond_y
      rw [← mul_assoc, ENNReal.mul_inv_cancel hy0 (measure_ne_top P _), one_mul] at hmul
      exact hmul.trans (mul_comm _ _)
  have hX_law : P.map X_t = unif := by
    ext S _
    rw [Measure.map_apply hX_meas (MeasurableSet.of_discrete)]
    have hrect_u := hrect S Set.univ
    simpa [Set.preimage_univ, Set.inter_univ] using hrect_u
  refine ⟨hX_law, ?_⟩
  refine indepFun_iff_measure_inter_preimage_eq_mul.2 fun S T _ _ ↦ ?_
  rw [← Measure.map_apply hX_meas (MeasurableSet.of_discrete), hX_law]
  exact hrect S T

private lemma permutedPosteriorMatchingRec_apply {k l : ℕ} [NeZero k]
    (μW : Measure ℝ) (κ : Kernel (Fin k) (Fin l)) (n : ℕ)
    (σ_seq : (t : Fin n) → (Fin t.1 → Fin l) → Equiv.Perm (Fin k))
    (t : Fin n) (w : ℝ) (y_prev : Fin t.1 → Fin l) :
    permutedPosteriorMatchingRec μW κ n σ_seq t (w, y_prev) =
      permutedPosteriorMatchingStep (σ_seq t y_prev)
        (conditionalPosteriorLaw μW κ t.1
          (permutedPosteriorMatchingRec μW κ t.1 (fun s ↦ σ_seq (Fin.castLE t.2.le s))) y_prev)
        w := by
  induction n with
  | zero => exact Fin.elim0 t
  | succ m ih =>
    revert y_prev
    refine Fin.lastCases ?_ ?_ t
    · intro y_prev
      dsimp [permutedPosteriorMatchingRec]
      simp only [Fin.lastCases_last]
      rfl
    · intro s y_prev
      rw [permutedPosteriorMatchingRec_castSucc]
      exact ih (fun u ↦ σ_seq u.castSucc) s y_prev

private lemma permutedPosteriorMatchingEncoder_cond_step {k l n : ℕ} [NeZero k]
    (μW : Measure ℝ) [IsProbabilityMeasure μW]
    (κ : Kernel (Fin k) (Fin l)) [IsMarkovKernel κ]
    (σ_seq : (t : Fin n) → (Fin t.1 → Fin l) → Equiv.Perm (Fin k)) (t : Fin n) :
    let φ := permutedPosteriorMatchingEncoder μW κ σ_seq
    let hφ := measurable_permutedPosteriorMatchingEncoder μW κ σ_seq
    ∀ y_prev : Fin t.1 → Fin l,
      feedbackMeasure μW κ φ hφ (outputPrefix (fun i ω ↦ ω.2.2 i) t ⁻¹' {y_prev}) ≠ 0 →
        ∃ σ : Equiv.Perm (Fin k),
          stepEncoder φ t y_prev =ᵐ[((feedbackMeasure μW κ φ hφ)[|
            outputPrefix (fun i ω ↦ ω.2.2 i) t ⁻¹' {y_prev}]).map Prod.fst]
          permutedPosteriorMatchingStep σ
            (((feedbackMeasure μW κ φ hφ)[|
              outputPrefix (fun i ω ↦ ω.2.2 i) t ⁻¹' {y_prev}]).map Prod.fst) := by
  intro φ hφ y_prev hy_pos
  refine ⟨σ_seq t y_prev, EventuallyEq.of_eq ?_⟩
  funext w
  have hpost := conditionalPosteriorLaw_eq_cond_map_prefix μW κ φ hφ t y_prev hy_pos
  have hpref_rec : prefixEncoder φ t.1 t.2.le =
      permutedPosteriorMatchingRec μW κ t.1 (fun s ↦ σ_seq (Fin.castLE t.2.le s)) :=
    prefixEncoder_permutedPosteriorMatchingRec μW κ n σ_seq t.1 t.2.le
  rw [← hpost, hpref_rec]
  exact permutedPosteriorMatchingRec_apply μW κ n σ_seq t w y_prev

/-- Every permuted posterior matching encoder belongs to `infoMaxEncoders μW κ n` whenever `μW`
is an atomless probability measure and the uniform input distribution achieves channel capacity. -/
theorem permutedPosteriorMatching_mem_infoMaxEncoders {k l n : ℕ} [NeZero k]
    (μW : Measure ℝ) [IsProbabilityMeasure μW] [NullSingletonClass μW]
    (κ : Kernel (Fin k) (Fin l)) [IsMarkovKernel κ]
    (hcap_unif : IsCapacityAchieving κ (ProbabilityTheory.uniformOn (Set.univ : Set (Fin k))))
    (σ_seq : (t : Fin n) → (Fin t.1 → Fin l) → Equiv.Perm (Fin k)) :
    permutedPosteriorMatchingEncoder μW κ σ_seq ∈ infoMaxEncoders μW κ n := by
  let φ := permutedPosteriorMatchingEncoder μW κ σ_seq
  have hφ : IsMeasurableEncoderSeq φ := measurable_permutedPosteriorMatchingEncoder μW κ σ_seq
  refine mem_infoMaxEncoders_of_sufficient μW κ φ hφ ?_ ?_
  · intro t
    rw [(indepFun_and_map_of_cond_map_uniform μW κ φ hφ t
      (permutedPosteriorMatchingEncoder_cond_step μW κ σ_seq t)).1]
    exact hcap_unif
  · intro t
    exact (indepFun_and_map_of_cond_map_uniform μW κ φ hφ t
      (permutedPosteriorMatchingEncoder_cond_step μW κ σ_seq t)).2

/-- Step-`t` evaluation of `permutedPosteriorMatchingEncoder` in terms of
`conditionalPosteriorLaw`. -/
theorem permutedPosteriorMatchingEncoder_apply {k l n : ℕ} [NeZero k]
    (μW : Measure ℝ) (κ : Kernel (Fin k) (Fin l))
    (σ_seq : (t : Fin n) → (Fin t.1 → Fin l) → Equiv.Perm (Fin k))
    (t : Fin n) (w : ℝ) (y_prev : Fin t.1 → Fin l) :
    permutedPosteriorMatchingEncoder μW κ σ_seq t (w, y_prev) =
      permutedPosteriorMatchingStep (σ_seq t y_prev)
        (conditionalPosteriorLaw μW κ t.1
          (prefixEncoder (permutedPosteriorMatchingEncoder μW κ σ_seq) t.1 t.2.le) y_prev) w := by
  dsimp [permutedPosteriorMatchingEncoder]
  rw [prefixEncoder_permutedPosteriorMatchingRec μW κ n σ_seq t.1 t.2.le]
  exact permutedPosteriorMatchingRec_apply μW κ n σ_seq t w y_prev

/-- The mutual information achieved by any permuted posterior matching encoder equals
$n \cdot C(\kappa)$ whenever $P_W$ is atomless and the uniform input achieves capacity. -/
theorem mutualInfoRV_permutedPosteriorMatching_eq {k l n : ℕ} [NeZero k]
    (μW : Measure ℝ) [IsProbabilityMeasure μW] [NullSingletonClass μW]
    (κ : Kernel (Fin k) (Fin l)) [IsMarkovKernel κ]
    (hcap_unif : IsCapacityAchieving κ (ProbabilityTheory.uniformOn (Set.univ : Set (Fin k))))
    (σ_seq : (t : Fin n) → (Fin t.1 → Fin l) → Equiv.Perm (Fin k)) :
    mutualInfoRV (fun ω ↦ ω.1) (outputTuple fun i ω ↦ ω.2.2 i)
        (feedbackMeasure μW κ (permutedPosteriorMatchingEncoder μW κ σ_seq)
          (measurable_permutedPosteriorMatchingEncoder μW κ σ_seq)) =
      (n : ℝ≥0∞) * channelCapacity κ := by
  let φ := permutedPosteriorMatchingEncoder μW κ σ_seq
  have hφ : IsMeasurableEncoderSeq φ := measurable_permutedPosteriorMatchingEncoder μW κ σ_seq
  have hdet := isDeterministicFeedbackProcess_iff.1
    (isDeterministicFeedbackProcess_feedbackMeasure μW κ φ hφ)
  exact hdet.1.mutualInfoRV_eq_mul_channelCapacity_of_sufficient
    ⟨φ, hφ, hdet.2.2⟩
    (fun t ↦ by
      rw [(indepFun_and_map_of_cond_map_uniform μW κ φ hφ t
        (permutedPosteriorMatchingEncoder_cond_step μW κ σ_seq t)).1]
      exact hcap_unif)
    (fun t ↦ (indepFun_and_map_of_cond_map_uniform μW κ φ hφ t
      (permutedPosteriorMatchingEncoder_cond_step μW κ σ_seq t)).2)

/-- The canonical posterior matching encoder belongs to `infoMaxEncoders μW κ n` when `μW` is
atomless and the uniform input achieves capacity. -/
theorem posteriorMatching_mem_infoMaxEncoders {k l n : ℕ} [NeZero k]
    (μW : Measure ℝ) [IsProbabilityMeasure μW] [NullSingletonClass μW]
    (κ : Kernel (Fin k) (Fin l)) [IsMarkovKernel κ]
    (hcap_unif : IsCapacityAchieving κ (ProbabilityTheory.uniformOn (Set.univ : Set (Fin k)))) :
    posteriorMatchingEncoder (n := n) μW κ ∈ infoMaxEncoders μW κ n :=
  permutedPosteriorMatching_mem_infoMaxEncoders μW κ hcap_unif _

theorem memLp_fst_feedbackMeasure {W' X' Y' : Type*}
    [MeasurableSpace W'] [MeasurableSpace X'] [MeasurableSpace Y']
    (μW : Measure W') [IsProbabilityMeasure μW] (κ : Kernel X' Y') [IsMarkovKernel κ]
    {n : ℕ} (φ : EncoderSeq W' X' Y' n) (hφ : IsMeasurableEncoderSeq φ)
    {wVal : W' → ℝ} (hw : MemLp wVal 2 μW) :
    MemLp (wVal ∘ Prod.fst) 2 (feedbackMeasure μW κ φ hφ) := by
  have hmap : (feedbackMeasure μW κ φ hφ).map Prod.fst = μW :=
    feedbackMeasure_map_source μW κ φ hφ
  refine (memLp_map_measure_iff ?_ measurable_fst.aemeasurable).1 (hmap.symm ▸ hw)
  rw [hmap]; exact hw.aestronglyMeasurable

theorem integral_sq_fst_feedbackMeasure {W' X' Y' : Type*}
    [MeasurableSpace W'] [MeasurableSpace X'] [MeasurableSpace Y']
    (μW : Measure W') [IsProbabilityMeasure μW] (κ : Kernel X' Y') [IsMarkovKernel κ]
    {n : ℕ} (φ : EncoderSeq W' X' Y' n) (hφ : IsMeasurableEncoderSeq φ)
    {wVal : W' → ℝ} (hw : AEStronglyMeasurable (fun w : W' ↦ wVal w ^ 2) μW) :
    ∫ ω, (wVal ∘ Prod.fst) ω ^ 2 ∂feedbackMeasure μW κ φ hφ = ∫ w, wVal w ^ 2 ∂μW := by
  have hmap : (feedbackMeasure μW κ φ hφ).map Prod.fst = μW :=
    feedbackMeasure_map_source μW κ φ hφ
  have hsq_aes : AEStronglyMeasurable (fun w : W' ↦ wVal w ^ 2)
      ((feedbackMeasure μW κ φ hφ).map Prod.fst) := hmap.symm ▸ hw
  change ∫ ω, (fun w : W' ↦ wVal w ^ 2) (Prod.fst ω) ∂feedbackMeasure μW κ φ hφ = _
  rw [← integral_map measurable_fst.aemeasurable hsq_aes, hmap]

end Theorem3InfoMaxAndOptimality

end Papers.arxiv_2606_09698
