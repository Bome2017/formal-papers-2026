module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio F. G. Buono, "From Bits to
   Mixed-Radix Keys: Horner Decomposition, Uniform Sampling, and the Information-Theoretic QKD
   Interface of the MR-OTP", arXiv:2606.18526 (v1), https://arxiv.org/abs/2606.18526v1, DOI:
   https://doi.org/10.5281/zenodo.20723997. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_18526.Horner
public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Ciphertext-Only Insolubility, Known-Plaintext Feasible Sets, and Query Lower Bounds

Formalization of Sections 8.1–8.6 (`arXiv:2606.18526v1`, Fabio F. G. Buono) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations
* `ciphertextPMF`, `ciphertextFeasibleBases`, `ciphertextPosterior`, `mapBaseCandidate`,
  `cor_co_insoluble_map_bound`, `cor_co_insoluble_erratum_counterexample`: ciphertext-only MAP.
* `IsConsistentBase`, `feasibleBases`, `card_feasibleBases`, `card_feasibleBases_succ_le`,
  `congruenceOnlyBases_eq_baseSpace`, `brpSuccessProb`, `brpFeasibleBaseline`,
  `bdpDistinguishingGap`: known-plaintext BRP/BDP setup and residual base uncertainty.
* `QueryTree`, `thm_query_lower_bound`, `query_upper_bound_exhaustive`,
  `query_lower_bound_exponential`, `feasibleBases_eq_singleton_worst_case`: deterministic query
  complexity lower and upper bounds.

## Source correspondence
* `prop:ciphertext-indep`, `cor:co-insoluble`: `ciphertextPMF_apply_toReal`,
  `cor_co_insoluble_map_bound`, `ciphertextPosterior_eq_of_radixProd_eq`.
* `def:brp`, `def:bdp`, `prop:residual-uncertainty`: `brpSuccessProb`, `bdpDistinguishingGap`,
  `feasibleBases`, `card_feasibleBases_succ_le`.
* `def:query-model`, `thm:query-lower-bound`: `QueryTree`, `thm_query_lower_bound`,
  `query_upper_bound_exhaustive`, `query_lower_bound_exponential`.

## Formalization Notes
* `cor:co-insoluble` (`MR-OTPHorner.tex:1101-1128`): MAP posterior can exceed `1 / |F(C)|`
  (`cor_co_insoluble_erratum_counterexample`; repaired in `cor_co_insoluble_map_bound`).
* `prop:residual-uncertainty` (`MR-OTPHorner.tex:1183-1206`): modular congruence without digit
  bounds `m, c < b'_i` eliminates no bases (`congruenceOnlyBases_eq_baseSpace`).
-/

public section

namespace Papers.arxiv_2606_18526

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory

/-! ### Section 8.2: Ciphertext Independence and Ciphertext-Only Insolubility -/

/-- Ciphertext distribution induced by encrypting `m` with a uniform key on `KeySpace b`. -/
noncomputable def ciphertextPMF {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i)
    (m : KeySpace b) : PMF (KeySpace b) :=
  let _ : Nonempty (KeySpace b) := nonempty_keySpace hb
  (PMF.uniformFintype (KeySpace b)).map (fun k ↦ mrOtpEncrypt b hb m k)
/-- Definitional unfolding of `ciphertextPMF`. -/
theorem ciphertextPMF_def {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i) (m : KeySpace b) :
    ciphertextPMF b hb m =
      let _ : Nonempty (KeySpace b) := nonempty_keySpace hb
      (PMF.uniformFintype (KeySpace b)).map (fun k ↦ mrOtpEncrypt b hb m k) := by rfl

/-- Under a uniform key on `KeySpace b`, `ciphertextPMF b hb m` is uniform on `KeySpace b`. -/
theorem ciphertextPMF_eq_uniform {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i) (m : KeySpace b) :
    ciphertextPMF b hb m =
      let _ : Nonempty (KeySpace b) := nonempty_keySpace hb
      PMF.uniformFintype (KeySpace b) := by
  let _ : Nonempty (KeySpace b) := nonempty_keySpace hb
  ext c
  rw [ciphertextPMF, PMF.map_apply]
  obtain ⟨k₀, hk₀, huniq⟩ := existsUnique_key_of_mrOtpEncrypt b hb m c
  rw [tsum_eq_single k₀]
  · simp [hk₀, PMF.uniformFintype_apply]
  · intro k hk
    have hne : c ≠ mrOtpEncrypt b hb m k := fun h ↦ hk (huniq k h.symm)
    simp [hne]

/-- Pointwise extended-real mass of each ciphertext under `ciphertextPMF`. -/
@[simp] theorem ciphertextPMF_apply {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i)
    (m c : KeySpace b) : ciphertextPMF b hb m c = (radixProd b : ℝ≥0∞)⁻¹ := by
  let _ : Nonempty (KeySpace b) := nonempty_keySpace hb
  rw [ciphertextPMF_eq_uniform, PMF.uniformFintype_apply, card_keySpace]

/-- Pointwise real probability of each ciphertext under `ciphertextPMF`:
`Pr[C = c | B = b] = ∏ i, 1 / b_i`, independent of `m`. -/
theorem ciphertextPMF_apply_toReal {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i)
    (m c : KeySpace b) :
    (ciphertextPMF b hb m c).toReal = ∏ i : Fin L, (1 / (b i : ℝ)) := by
  rw [ciphertextPMF_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, radixProd_def,
    Nat.cast_prod, ← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ (one_div (b i : ℝ)).symm

/-- Measure-theoretic pushforward form of ciphertext independence via `uniformOn`. -/
theorem uniformOn_mrOtpEncrypt_singleton {L : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i)
    (m c : KeySpace b) :
    ((uniformOn (Set.univ : Set (KeySpace b))).map (fun k ↦ mrOtpEncrypt b hb m k)).real {c} =
      ∏ i : Fin L, (1 / (b i : ℝ)) := by
  have heq : (fun k ↦ mrOtpEncrypt b hb m k) = (mrOtpEncryptEquivLeft b hb m) :=
    funext fun k ↦ (mrOtpEncryptEquivLeft_apply b hb m k).symm
  rw [heq, (mrOtpEncryptEquivLeft b hb m).map_uniformOn_univ]
  have hsingle : ({c} : Set (KeySpace b)) = (({c} : Finset (KeySpace b)) : Set (KeySpace b)) :=
    by simp
  rw [hsingle, Finset.uniformOn_univ_real_finset, Finset.card_singleton, Nat.cast_one,
    card_keySpace, radixProd_def, Nat.cast_prod]
  simp only [one_div, Finset.prod_inv_distrib]

/-- The finite ambient space `{2, ..., bMax}^L` of valid mixed-radix base sequences. -/
def baseSpace (L bMax : ℕ) : Finset (Fin L → ℕ) :=
  Fintype.piFinset fun _ : Fin L ↦ Finset.Icc 2 bMax
/-- Definitional unfolding of `baseSpace`. -/
theorem baseSpace_def (L bMax : ℕ) :
    baseSpace L bMax = Fintype.piFinset fun _ : Fin L ↦ Finset.Icc 2 bMax := by rfl
/-- Membership characterization for `baseSpace L bMax`. -/
@[simp] theorem mem_baseSpace_iff {L bMax : ℕ} {b : Fin L → ℕ} :
    b ∈ baseSpace L bMax ↔ ∀ i : Fin L, 2 ≤ b i ∧ b i ≤ bMax := by
  simp [baseSpace, Fintype.mem_piFinset]
/-- Cardinality of `baseSpace L bMax` equals `(bMax - 1) ^ L`. -/
theorem card_baseSpace (L bMax : ℕ) : (baseSpace L bMax).card = (bMax - 1) ^ L := by
  rw [baseSpace, Fintype.card_piFinset_const, Nat.card_Icc]; simp
/-- `baseSpace L bMax` is nonempty whenever `2 ≤ bMax`. -/
theorem nonempty_baseSpace (L : ℕ) {bMax : ℕ} (hbMax : 2 ≤ bMax) : (baseSpace L bMax).Nonempty :=
  ⟨fun _ ↦ 2, mem_baseSpace_iff.mpr fun _ ↦ ⟨le_rfl, hbMax⟩⟩

/-- Feasible set `F(c) = {B' ∈ {2, ..., bMax}^L : b'_i > c_i ∀ i}` consistent with `c`. -/
def ciphertextFeasibleBases {L : ℕ} (bMax : ℕ) (c : Fin L → ℕ) : Finset (Fin L → ℕ) :=
  Fintype.piFinset fun i : Fin L ↦ Finset.Icc (max 2 (c i + 1)) bMax
/-- Definitional unfolding of `ciphertextFeasibleBases`. -/
theorem ciphertextFeasibleBases_def {L : ℕ} (bMax : ℕ) (c : Fin L → ℕ) :
    ciphertextFeasibleBases bMax c =
      Fintype.piFinset fun i : Fin L ↦ Finset.Icc (max 2 (c i + 1)) bMax := by rfl
/-- Membership characterization for `ciphertextFeasibleBases`. -/
@[simp] theorem mem_ciphertextFeasibleBases_iff {L bMax : ℕ} {c b : Fin L → ℕ} :
    b ∈ ciphertextFeasibleBases bMax c ↔
      (∀ i, 2 ≤ b i ∧ b i ≤ bMax) ∧ (∀ i, c i < b i) := by
  simp only [ciphertextFeasibleBases, Fintype.mem_piFinset, Finset.mem_Icc, Nat.max_le,
    Nat.succ_le_iff]
  exact ⟨fun h ↦ ⟨fun i ↦ ⟨(h i).1.1, (h i).2⟩, fun i ↦ (h i).1.2⟩,
    fun ⟨hb, hc⟩ i ↦ ⟨⟨(hb i).1, hc i⟩, (hb i).2⟩⟩

/-- `ciphertextFeasibleBases bMax c` is a subset of `baseSpace L bMax`. -/
theorem ciphertextFeasibleBases_subset_baseSpace {L : ℕ} (bMax : ℕ) (c : Fin L → ℕ) :
    ciphertextFeasibleBases bMax c ⊆ baseSpace L bMax := fun _ hb ↦
  mem_baseSpace_iff.mpr (mem_ciphertextFeasibleBases_iff.mp hb).1

/-- Product cardinality formula for `ciphertextFeasibleBases`. -/
theorem card_ciphertextFeasibleBases {L : ℕ} (bMax : ℕ) (c : Fin L → ℕ) :
    (ciphertextFeasibleBases bMax c).card =
      ∏ i : Fin L, (bMax + 1 - max 2 (c i + 1)) := by
  rw [ciphertextFeasibleBases, Fintype.card_piFinset]
  simp [Nat.card_Icc]

/-- Every base sequence in `ciphertextFeasibleBases bMax c` has strictly positive ciphertext
likelihood and admits a unique key encrypting any valid message `m` to `c`. -/
theorem consistent_of_mem_ciphertextFeasibleBases {L bMax : ℕ} {c b : Fin L → ℕ}
    (hb : b ∈ ciphertextFeasibleBases bMax c) :
    let hbPos : ∀ i, 0 < b i := fun i ↦
      lt_of_lt_of_le Nat.zero_lt_two ((mem_ciphertextFeasibleBases_iff.mp hb).1 i).1
    let cKey : KeySpace b := fun i ↦ ⟨c i, (mem_ciphertextFeasibleBases_iff.mp hb).2 i⟩
    0 < (∏ i : Fin L, (1 / (b i : ℝ))) ∧
      ∀ m : KeySpace b, ∃! k : KeySpace b, mrOtpEncrypt b hbPos m k = cKey := by
  intro hbPos cKey
  refine ⟨Finset.prod_pos fun i _ ↦ ?_, fun m ↦ existsUnique_key_of_mrOtpEncrypt b hbPos m cKey⟩
  exact div_pos zero_lt_one (Nat.cast_pos.mpr (hbPos i))

/-- Ciphertext likelihood `(radixProd b)⁻¹` when `∀ i, c i < b i`, and `0` otherwise. -/
noncomputable def ciphertextLikelihood {L : ℕ} (c b : Fin L → ℕ) : ℝ :=
  by classical exact if ∀ i, c i < b i then (radixProd b : ℝ)⁻¹ else 0

/-- Definitional unfolding of `ciphertextLikelihood`. -/
theorem ciphertextLikelihood_def {L : ℕ} (c b : Fin L → ℕ) :
    ciphertextLikelihood c b =
      by classical exact if ∀ i, c i < b i then (radixProd b : ℝ)⁻¹ else 0 := by rfl

/-- Exact Bayes posterior probability `Pr[B = b | C = c]` under a uniform prior on
`baseSpace L bMax`. -/
noncomputable def ciphertextPosterior {L : ℕ} (bMax : ℕ) (c b : Fin L → ℕ) : ℝ :=
  ciphertextLikelihood c b / ∑ b' ∈ baseSpace L bMax, ciphertextLikelihood c b'

/-- Definitional unfolding of `ciphertextPosterior`. -/
theorem ciphertextPosterior_def {L : ℕ} (bMax : ℕ) (c b : Fin L → ℕ) :
    ciphertextPosterior bMax c b =
      ciphertextLikelihood c b / ∑ b' ∈ baseSpace L bMax, ciphertextLikelihood c b' := by rfl

private lemma sum_ciphertextLikelihood_eq_feasible {L : ℕ} (bMax : ℕ) (c : Fin L → ℕ) :
    ∑ b' ∈ baseSpace L bMax, ciphertextLikelihood c b' =
      ∑ b' ∈ ciphertextFeasibleBases bMax c, (radixProd b' : ℝ)⁻¹ := by
  classical
  have hfilter :
      (baseSpace L bMax).filter (fun b' ↦ ∀ i, c i < b' i) = ciphertextFeasibleBases bMax c := by
    ext b'
    simp [mem_baseSpace_iff, mem_ciphertextFeasibleBases_iff]
  rw [← hfilter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun b' _ ↦ ?_
  simp [ciphertextLikelihood]

/-- For every `b ∈ ciphertextFeasibleBases bMax c`, the Bayes posterior equals
`(radixProd b)⁻¹ / ∑ b' ∈ F(c), (radixProd b')⁻¹`. -/
theorem ciphertextPosterior_eq_of_mem {L bMax : ℕ} {c b : Fin L → ℕ}
    (hb : b ∈ ciphertextFeasibleBases bMax c) :
    ciphertextPosterior bMax c b =
      (radixProd b : ℝ)⁻¹ / ∑ b' ∈ ciphertextFeasibleBases bMax c, (radixProd b' : ℝ)⁻¹ := by
  classical
  have hc : ∀ i, c i < b i := (mem_ciphertextFeasibleBases_iff.mp hb).2
  rw [ciphertextPosterior, sum_ciphertextLikelihood_eq_feasible, ciphertextLikelihood,
    ite_eq_left_iff.mpr fun h ↦ absurd hc h]

/-- For `b ∉ ciphertextFeasibleBases bMax c` with `b ∈ baseSpace L bMax`, the Bayes posterior
is `0`. -/
theorem ciphertextPosterior_eq_zero_of_not_mem {L bMax : ℕ} {c b : Fin L → ℕ}
    (hbSpace : b ∈ baseSpace L bMax) (hbNot : b ∉ ciphertextFeasibleBases bMax c) :
    ciphertextPosterior bMax c b = 0 := by
  classical
  have hnotc : ¬ ∀ i, c i < b i := fun hc ↦
    hbNot (mem_ciphertextFeasibleBases_iff.mpr ⟨mem_baseSpace_iff.mp hbSpace, hc⟩)
  rw [ciphertextPosterior, ciphertextLikelihood, ite_eq_right_iff.mpr fun h ↦ absurd h hnotc,
    zero_div]

/-- The Bayes posterior over `ciphertextFeasibleBases bMax c` sums to `1` whenever `F(c)` is
nonempty. -/
theorem sum_ciphertextPosterior_eq_one {L bMax : ℕ} {c : Fin L → ℕ}
    (hne : (ciphertextFeasibleBases bMax c).Nonempty) :
    ∑ b ∈ ciphertextFeasibleBases bMax c, ciphertextPosterior bMax c b = 1 := by
  have hden_pos : 0 < ∑ b' ∈ ciphertextFeasibleBases bMax c, (radixProd b' : ℝ)⁻¹ := by
    refine Finset.sum_pos (fun b' hb' ↦ ?_) hne
    have hbPos : ∀ i, 0 < b' i := fun i ↦
      lt_of_lt_of_le Nat.zero_lt_two ((mem_ciphertextFeasibleBases_iff.mp hb').1 i).1
    exact inv_pos.mpr (Nat.cast_pos.mpr (radixProd_pos hbPos))
  calc
    ∑ b ∈ ciphertextFeasibleBases bMax c, ciphertextPosterior bMax c b
      = ∑ b ∈ ciphertextFeasibleBases bMax c,
          ((radixProd b : ℝ)⁻¹ /
            ∑ b' ∈ ciphertextFeasibleBases bMax c, (radixProd b' : ℝ)⁻¹) :=
        Finset.sum_congr rfl fun b hb ↦ ciphertextPosterior_eq_of_mem hb
    _ = (∑ b ∈ ciphertextFeasibleBases bMax c, (radixProd b : ℝ)⁻¹) /
          ∑ b' ∈ ciphertextFeasibleBases bMax c, (radixProd b' : ℝ)⁻¹ := by
        rw [Finset.sum_div]
    _ = 1 := div_self hden_pos.ne'

/-- Iso-product indistinguishability: any two feasible base sequences `b₁, b₂ ∈ F(c)` with
equal total product `radixProd b₁ = radixProd b₂` receive identical Bayes posterior
probability given `c`. -/
theorem ciphertextPosterior_eq_of_radixProd_eq {L bMax : ℕ} {c b₁ b₂ : Fin L → ℕ}
    (hb₁ : b₁ ∈ ciphertextFeasibleBases bMax c) (hb₂ : b₂ ∈ ciphertextFeasibleBases bMax c)
    (hprod : radixProd b₁ = radixProd b₂) :
    ciphertextPosterior bMax c b₁ = ciphertextPosterior bMax c b₂ := by
  rw [ciphertextPosterior_eq_of_mem hb₁, ciphertextPosterior_eq_of_mem hb₂, hprod]

/-- The canonical minimal-radix MAP candidate `b*_i = max 2 (c_i + 1)` given ciphertext `c`. -/
def mapBaseCandidate {L : ℕ} (c : Fin L → ℕ) : Fin L → ℕ :=
  fun i ↦ max 2 (c i + 1)

/-- Definitional unfolding of `mapBaseCandidate`. -/
theorem mapBaseCandidate_def {L : ℕ} (c : Fin L → ℕ) :
    mapBaseCandidate c = fun i ↦ max 2 (c i + 1) := by rfl

/-- Pointwise evaluation of `mapBaseCandidate`. -/
@[simp]
theorem mapBaseCandidate_apply {L : ℕ} (c : Fin L → ℕ) (i : Fin L) :
    mapBaseCandidate c i = max 2 (c i + 1) := by rfl

/-- `mapBaseCandidate c` belongs to `ciphertextFeasibleBases bMax c` whenever `F(c)` is
nonempty. -/
theorem mapBaseCandidate_mem_ciphertextFeasibleBases {L bMax : ℕ} {c : Fin L → ℕ}
    (hne : (ciphertextFeasibleBases bMax c).Nonempty) :
    mapBaseCandidate c ∈ ciphertextFeasibleBases bMax c := by
  obtain ⟨b₀, hb₀⟩ := hne
  obtain ⟨hb₀Range, hc₀⟩ := mem_ciphertextFeasibleBases_iff.mp hb₀
  refine mem_ciphertextFeasibleBases_iff.mpr ⟨fun i ↦ ⟨le_max_left 2 _, ?_⟩, fun i ↦ ?_⟩
  · have h2Max : 2 ≤ bMax := le_trans (hb₀Range i).1 (hb₀Range i).2
    exact max_le h2Max (Nat.succ_le_of_lt (lt_of_lt_of_le (hc₀ i) (hb₀Range i).2))
  · exact lt_of_lt_of_le (Nat.lt_succ_self (c i)) (le_max_right 2 _)

/-- `mapBaseCandidate c` minimizes `radixProd` over `ciphertextFeasibleBases bMax c`. -/
theorem radixProd_mapBaseCandidate_le {L bMax : ℕ} {c b : Fin L → ℕ}
    (hb : b ∈ ciphertextFeasibleBases bMax c) :
    radixProd (mapBaseCandidate c) ≤ radixProd b := by
  obtain ⟨hbRange, hc⟩ := mem_ciphertextFeasibleBases_iff.mp hb
  rw [radixProd_def, radixProd_def]
  refine Finset.prod_le_prod fun i _ ↦ ?_
  exact max_le (hbRange i).1 (Nat.succ_le_of_lt (hc i))

/-- Repaired MAP optimality bound (`cor:co-insoluble`): given ciphertext `c`, every candidate
`b ∈ baseSpace L bMax` has Bayes posterior probability bounded above by that of
`mapBaseCandidate c`. -/
theorem cor_co_insoluble_map_bound {L bMax : ℕ} {c b : Fin L → ℕ}
    (hb : b ∈ baseSpace L bMax) :
    ciphertextPosterior bMax c b ≤ ciphertextPosterior bMax c (mapBaseCandidate c) := by
  by_cases hmem : b ∈ ciphertextFeasibleBases bMax c
  · have hmapMem : mapBaseCandidate c ∈ ciphertextFeasibleBases bMax c :=
      mapBaseCandidate_mem_ciphertextFeasibleBases ⟨b, hmem⟩
    rw [ciphertextPosterior_eq_of_mem hmem, ciphertextPosterior_eq_of_mem hmapMem]
    have hden_nonneg : 0 ≤ ∑ b' ∈ ciphertextFeasibleBases bMax c, (radixProd b' : ℝ)⁻¹ :=
      Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)
    refine div_le_div_of_nonneg_right ?_ hden_nonneg
    have hmapPos : ∀ i, 0 < mapBaseCandidate c i := fun i ↦
      lt_of_lt_of_le Nat.zero_lt_two (le_max_left 2 _)
    exact inv_anti₀ (Nat.cast_pos.mpr (radixProd_pos hmapPos))
      (Nat.cast_le.mpr (radixProd_mapBaseCandidate_le hmem))
  · rw [ciphertextPosterior_eq_zero_of_not_mem hb hmem]
    by_cases hne : (ciphertextFeasibleBases bMax c).Nonempty
    · have hmapMem : mapBaseCandidate c ∈ ciphertextFeasibleBases bMax c :=
        mapBaseCandidate_mem_ciphertextFeasibleBases hne
      rw [ciphertextPosterior_eq_of_mem hmapMem]
      exact div_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _))
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hsum0 : ∑ b' ∈ baseSpace L bMax, ciphertextLikelihood c b' = 0 := by
        rw [sum_ciphertextLikelihood_eq_feasible, hne, Finset.sum_empty]
      rw [ciphertextPosterior, hsum0, div_zero]

/-- Concrete counterexample to the `1 / |F(C)|` upper bound in `cor:co-insoluble`:
for `L = 1`, `bMax = 3`, and `c = fun _ ↦ 0`, `F(0) = {![2], ![3]}` has cardinality `2`
(`1 / |F(0)| = 1/2`), whereas the MAP estimator `b* = ![2]` has conditional posterior
`Pr[B = ![2] | C = ![0]] = 3/5 > 1/2`, and unconditional recovery probability `2/3 > 7/12`. -/
theorem cor_co_insoluble_erratum_counterexample :
    let c0 : Fin 1 → ℕ := fun _ ↦ 0
    let b2 : Fin 1 → ℕ := fun _ ↦ 2
    let b3 : Fin 1 → ℕ := fun _ ↦ 3
    ciphertextFeasibleBases 3 c0 = {b2, b3} ∧
      (ciphertextFeasibleBases 3 c0).card = 2 ∧
      mapBaseCandidate c0 = b2 ∧
      ciphertextPosterior 3 c0 b2 = 3 / 5 ∧
      (1 : ℝ) / ((ciphertextFeasibleBases 3 c0).card : ℝ) < ciphertextPosterior 3 c0 b2 ∧
      ((1 : ℝ) / 2) * ((1 : ℝ) / 2 + (1 : ℝ) / 2) + ((1 : ℝ) / 2) * ((1 : ℝ) / 3) = 2 / 3 ∧
      ((1 : ℝ) / 2) * ((1 : ℝ) / 2 * ((1 : ℝ) / 2) + (1 : ℝ) / 3 * ((1 : ℝ) / 2)) +
        ((1 : ℝ) / 2) * ((1 : ℝ) / 2 * ((1 : ℝ) / 2) +
          (1 : ℝ) / 3 * ((1 : ℝ) / 2) + (1 : ℝ) / 3 * 1) = 7 / 12 := by
  intro c0 b2 b3
  have hF : ciphertextFeasibleBases 3 c0 = {b2, b3} := by
    ext b
    simp only [mem_ciphertextFeasibleBases_iff, Finset.mem_insert, Finset.mem_singleton,
      c0, b2, b3]
    constructor
    · rintro ⟨hb, _⟩
      have h0 := hb 0
      have hcases : b 0 = 2 ∨ b 0 = 3 := by omega
      rcases hcases with h2 | h3
      · left; ext i; fin_cases i; exact h2
      · right; ext i; fin_cases i; exact h3
    · rintro (rfl | rfl) <;>
        exact ⟨fun i ↦ by fin_cases i; decide, fun i ↦ by fin_cases i; decide⟩
  have hne : b2 ≠ b3 := fun h ↦ by
    have := congrFun h 0
    simp [b2, b3] at this
  have hcard : (ciphertextFeasibleBases 3 c0).card = 2 := by
    rw [hF, Finset.card_pair hne]
  have hmap : mapBaseCandidate c0 = b2 := by
    ext i; fin_cases i; simp [mapBaseCandidate, c0, b2]
  have hb2Mem : b2 ∈ ciphertextFeasibleBases 3 c0 := by rw [hF]; simp
  have hpost : ciphertextPosterior 3 c0 b2 = 3 / 5 := by
    rw [ciphertextPosterior_eq_of_mem hb2Mem, hF, Finset.sum_pair hne]
    have hp2 : (radixProd b2 : ℝ) = 2 := by rw [radixProd_def]; simp [b2]
    have hp3 : (radixProd b3 : ℝ) = 3 := by rw [radixProd_def]; simp [b3]
    rw [hp2, hp3]
    norm_num
  refine ⟨hF, hcard, hmap, hpost, ?_, by norm_num, by norm_num⟩
  rw [hcard, hpost]
  norm_num

/-! ### Section 8.3–8.4: BRP, BDP, and Known-Plaintext Feasible Base Sets -/

/-- Consistency of a base sequence `b : Fin L → ℕ` with `T` plaintext-ciphertext digit pairs
`pairs : Fin T → (Fin L → ℕ) × (Fin L → ℕ)`: every digit lies strictly below `b i` and
`c_i^(t) ≡ m_i^(t) + k (mod b_i)` for some key digit `k < b_i`. -/
def IsConsistentBase {L T : ℕ} (pairs : Fin T → (Fin L → ℕ) × (Fin L → ℕ))
    (b : Fin L → ℕ) : Prop :=
  ∀ (t : Fin T) (i : Fin L),
    (pairs t).1 i < b i ∧ (pairs t).2 i < b i ∧
      ∃ k < b i, (pairs t).2 i = ((pairs t).1 i + k) % b i

/-- Definitional unfolding of `IsConsistentBase`. -/
theorem isConsistentBase_def {L T : ℕ} (pairs : Fin T → (Fin L → ℕ) × (Fin L → ℕ))
    (b : Fin L → ℕ) :
    IsConsistentBase pairs b ↔
      ∀ (t : Fin T) (i : Fin L),
        (pairs t).1 i < b i ∧ (pairs t).2 i < b i ∧
          ∃ k < b i, (pairs t).2 i = ((pairs t).1 i + k) % b i := by rfl

/-- `IsConsistentBase pairs b` holds if and only if `max (m_i^(t)) (c_i^(t)) < b_i` for all
`t` and `i`. -/
theorem isConsistentBase_iff_max_lt {L T : ℕ}
    (pairs : Fin T → (Fin L → ℕ) × (Fin L → ℕ)) (b : Fin L → ℕ) :
    IsConsistentBase pairs b ↔
      ∀ (t : Fin T) (i : Fin L), max ((pairs t).1 i) ((pairs t).2 i) < b i := by
  rw [isConsistentBase_def]
  constructor
  · intro h t i
    obtain ⟨hm, hc, _⟩ := h t i
    exact max_lt hm hc
  · intro h t i
    have hm : (pairs t).1 i < b i := lt_of_le_of_lt (le_max_left _ _) (h t i)
    have hc : (pairs t).2 i < b i := lt_of_le_of_lt (le_max_right _ _) (h t i)
    have hbPos : 0 < b i := lt_of_le_of_lt (Nat.zero_le _) hm
    refine ⟨hm, hc, ((pairs t).2 i + (b i - (pairs t).1 i)) % b i, Nat.mod_lt _ hbPos, ?_⟩
    rw [Nat.add_mod_mod]
    calc
      (pairs t).2 i = (b i + (pairs t).2 i) % b i := by
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt hc]
      _ = (((pairs t).1 i + (b i - (pairs t).1 i)) + (pairs t).2 i) % b i := by
        rw [Nat.add_sub_of_le hm.le]
      _ = ((pairs t).1 i + ((pairs t).2 i + (b i - (pairs t).1 i))) % b i := by ac_rfl

/-- The known-plaintext feasible set `F_T` (`prop:residual-uncertainty`) of base sequences in
`baseSpace L bMax` consistent with all `T` plaintext-ciphertext pairs. -/
noncomputable def feasibleBases {L T : ℕ} (bMax : ℕ)
    (pairs : Fin T → (Fin L → ℕ) × (Fin L → ℕ)) : Finset (Fin L → ℕ) :=
  by classical exact (baseSpace L bMax).filter fun b ↦ IsConsistentBase pairs b

/-- Definitional unfolding of `feasibleBases`. -/
theorem feasibleBases_def {L T : ℕ} (bMax : ℕ)
    (pairs : Fin T → (Fin L → ℕ) × (Fin L → ℕ)) :
    feasibleBases bMax pairs =
      by classical exact (baseSpace L bMax).filter fun b ↦ IsConsistentBase pairs b := by rfl

/-- Membership characterization for `feasibleBases bMax pairs`. -/
@[simp]
theorem mem_feasibleBases_iff {L T bMax : ℕ}
    {pairs : Fin T → (Fin L → ℕ) × (Fin L → ℕ)} {b : Fin L → ℕ} :
    b ∈ feasibleBases bMax pairs ↔
      (∀ i, 2 ≤ b i ∧ b i ≤ bMax) ∧
        ∀ (t : Fin T) (i : Fin L), max ((pairs t).1 i) ((pairs t).2 i) < b i := by
  classical
  rw [feasibleBases, Finset.mem_filter, mem_baseSpace_iff, isConsistentBase_iff_max_lt]

/-- Exact product cardinality formula for `feasibleBases bMax pairs`. -/
theorem card_feasibleBases {L T : ℕ} (bMax : ℕ)
    (pairs : Fin T → (Fin L → ℕ) × (Fin L → ℕ)) :
    (feasibleBases bMax pairs).card =
      ∏ i : Fin L,
        (bMax + 1 - max 2 (1 + Finset.univ.sup fun t : Fin T ↦
          max ((pairs t).1 i) ((pairs t).2 i))) := by
  have heq :
      feasibleBases bMax pairs =
        Fintype.piFinset fun i : Fin L ↦
          Finset.Icc
            (max 2 (1 + Finset.univ.sup fun t : Fin T ↦ max ((pairs t).1 i) ((pairs t).2 i)))
            bMax := by
    ext b
    simp only [mem_feasibleBases_iff, Fintype.mem_piFinset, Finset.mem_Icc, Nat.max_le]
    constructor
    · rintro ⟨hb, hmax⟩ i
      refine ⟨⟨(hb i).1, ?_⟩, (hb i).2⟩
      rw [Nat.add_comm, Nat.add_one_le_iff,
        Finset.sup_lt_iff (lt_of_lt_of_le Nat.zero_lt_two (hb i).1)]
      exact fun t _ ↦ hmax t i
    · intro h
      refine ⟨fun i ↦ ⟨(h i).1.1, (h i).2⟩, fun t i ↦ ?_⟩
      have hlt : (Finset.univ.sup fun s : Fin T ↦ max ((pairs s).1 i) ((pairs s).2 i)) < b i :=
        Nat.add_one_le_iff.mp (by have := (h i).1.2; omega)
      exact lt_of_le_of_lt
        (Finset.le_sup (f := fun s : Fin T ↦ max ((pairs s).1 i) ((pairs s).2 i))
          (Finset.mem_univ t)) hlt
  rw [heq, Fintype.card_piFinset]
  simp [Nat.card_Icc]

/-- With `T = 0` observed pairs, `feasibleBases bMax pairs = baseSpace L bMax`. -/
@[simp]
theorem feasibleBases_zero {L : ℕ} (bMax : ℕ)
    (pairs : Fin 0 → (Fin L → ℕ) × (Fin L → ℕ)) :
    feasibleBases bMax pairs = baseSpace L bMax := by
  ext b
  simp

/-- Adding a `(T + 1)`-st plaintext-ciphertext pair shrinks the feasible set:
`F_{T+1} ⊆ F_T` (`prop:residual-uncertainty`). -/
theorem feasibleBases_succ_subset {L T : ℕ} (bMax : ℕ)
    (pairs : Fin (T + 1) → (Fin L → ℕ) × (Fin L → ℕ)) :
    feasibleBases bMax pairs ⊆ feasibleBases bMax (fun t : Fin T ↦ pairs t.castSucc) := by
  intro b hb
  obtain ⟨hbRange, hmax⟩ := mem_feasibleBases_iff.mp hb
  exact mem_feasibleBases_iff.mpr ⟨hbRange, fun t i ↦ hmax t.castSucc i⟩

/-- Antitonicity of `|F_T|` in the sample count `T` (`prop:residual-uncertainty`). -/
theorem card_feasibleBases_succ_le {L T : ℕ} (bMax : ℕ)
    (pairs : Fin (T + 1) → (Fin L → ℕ) × (Fin L → ℕ)) :
    (feasibleBases bMax pairs).card ≤
      (feasibleBases bMax (fun t : Fin T ↦ pairs t.castSucc)).card :=
  Finset.card_le_card (feasibleBases_succ_subset bMax pairs)

/-- Erratum clarification for the display equation in `prop:residual-uncertainty`:
checking only the modular congruence `c_i^(t) ≡ m_i^(t) + k [MOD b'_i]` for some
`k < b'_i` without the digit bounds `m_i^(t) < b'_i` and `c_i^(t) < b'_i` eliminates
zero bases from `baseSpace L bMax`. -/
noncomputable def congruenceOnlyBases {L T : ℕ} (bMax : ℕ)
    (pairs : Fin T → (Fin L → ℕ) × (Fin L → ℕ)) : Finset (Fin L → ℕ) :=
  by
    classical
    exact (baseSpace L bMax).filter fun b ↦
      ∀ (t : Fin T) (i : Fin L), ∃ k < b i, (pairs t).2 i ≡ (pairs t).1 i + k [MOD b i]

/-- Definitional unfolding of `congruenceOnlyBases`. -/
theorem congruenceOnlyBases_def {L T : ℕ} (bMax : ℕ)
    (pairs : Fin T → (Fin L → ℕ) × (Fin L → ℕ)) :
    congruenceOnlyBases bMax pairs =
      by
        classical
        exact (baseSpace L bMax).filter fun b ↦
          ∀ (t : Fin T) (i : Fin L), ∃ k < b i, (pairs t).2 i ≡ (pairs t).1 i + k [MOD b i] := by
  rfl

/-- Without the digit bounds `m_i^(t) < b'_i` and `c_i^(t) < b'_i`, `congruenceOnlyBases`
equals all of `baseSpace L bMax`. -/
theorem congruenceOnlyBases_eq_baseSpace {L T : ℕ} (bMax : ℕ)
    (pairs : Fin T → (Fin L → ℕ) × (Fin L → ℕ)) :
    congruenceOnlyBases bMax pairs = baseSpace L bMax := by
  classical
  ext b
  simp only [congruenceOnlyBases, Finset.mem_filter, and_iff_left_iff_imp, mem_baseSpace_iff]
  intro hb t i
  have hbPos : 0 < b i := lt_of_lt_of_le Nat.zero_lt_two (hb i).1
  let k := ((pairs t).2 i + (b i - (pairs t).1 i % b i)) % b i
  refine ⟨k, Nat.mod_lt _ hbPos, ?_⟩
  change (pairs t).2 i % b i = ((pairs t).1 i + k) % b i
  have hmod_le : (pairs t).1 i % b i ≤ b i := (Nat.mod_lt _ hbPos).le
  have hsum : ((pairs t).1 i + k) % b i = (pairs t).2 i % b i := by
    calc
      ((pairs t).1 i + k) % b i
        = ((pairs t).1 i % b i + ((pairs t).2 i + (b i - (pairs t).1 i % b i))) % b i := by
          simp [k, Nat.add_mod]
      _ = (((pairs t).1 i % b i + (b i - (pairs t).1 i % b i)) + (pairs t).2 i) % b i := by
          ac_rfl
      _ = (b i + (pairs t).2 i) % b i := by rw [Nat.add_sub_of_le hmod_le]
      _ = (pairs t).2 i % b i := Nat.add_mod_left _ _
  exact hsum.symm

/-- Pair vector `((m^(t), c^(t)))_{t : Fin T}` extracted as natural numbers from valid
`KeySpace b` plaintexts and ciphertexts. -/
def toNatPairs {L T : ℕ} {b : Fin L → ℕ}
    (mSeq cSeq : Fin T → KeySpace b) : Fin T → (Fin L → ℕ) × (Fin L → ℕ) :=
  fun t ↦ (fun i ↦ (mSeq t i).val, fun i ↦ (cSeq t i).val)

/-- Definitional unfolding of `toNatPairs`. -/
theorem toNatPairs_def {L T : ℕ} {b : Fin L → ℕ}
    (mSeq cSeq : Fin T → KeySpace b) :
    toNatPairs mSeq cSeq = fun t ↦ (fun i ↦ (mSeq t i).val, fun i ↦ (cSeq t i).val) := by rfl

/-- Pointwise evaluation of `toNatPairs`. -/
@[simp]
theorem toNatPairs_apply {L T : ℕ} {b : Fin L → ℕ}
    (mSeq cSeq : Fin T → KeySpace b) (t : Fin T) :
    toNatPairs mSeq cSeq t = (fun i ↦ (mSeq t i).val, fun i ↦ (cSeq t i).val) := by rfl

/-- Every plaintext-ciphertext tuple generated under `b ∈ baseSpace L bMax` keeps `b` inside
`feasibleBases bMax (toNatPairs mSeq cSeq)`. -/
theorem mem_feasibleBases_toNatPairs {L T bMax : ℕ} {b : Fin L → ℕ}
    (hb : b ∈ baseSpace L bMax) (mSeq cSeq : Fin T → KeySpace b) :
    b ∈ feasibleBases bMax (toNatPairs mSeq cSeq) :=
  mem_feasibleBases_iff.mpr
    ⟨mem_baseSpace_iff.mp hb, fun t i ↦ max_lt (mSeq t i).isLt (cSeq t i).isLt⟩

/-- Distribution of `T` fresh uniform keys `K^{(1)}, ..., K^{(T)}` on `KeySpace b`
(`def:brp`, `def:bdp`). -/
noncomputable def multiSessionKeyPMF {L : ℕ} (T : ℕ) (b : Fin L → ℕ)
    (hb : ∀ i, 0 < b i) : PMF (Fin T → KeySpace b) :=
  let _ : Nonempty (KeySpace b) := nonempty_keySpace hb
  PMF.uniformFintype (Fin T → KeySpace b)

/-- Definitional unfolding of `multiSessionKeyPMF`. -/
theorem multiSessionKeyPMF_def {L : ℕ} (T : ℕ) (b : Fin L → ℕ) (hb : ∀ i, 0 < b i) :
    multiSessionKeyPMF T b hb =
      let _ : Nonempty (KeySpace b) := nonempty_keySpace hb
      PMF.uniformFintype (Fin T → KeySpace b) := by rfl

/-- Under `T` fresh uniform keys on `KeySpace b`, the `T` ciphertexts
`t ↦ mrOtpEncrypt b hb (mSeq t) (kSeq t)` are uniformly distributed on `Fin T → KeySpace b`
independently of `mSeq`. -/
theorem multiSessionCipherPMF_eq_uniform {L T : ℕ} (b : Fin L → ℕ) (hb : ∀ i, 0 < b i)
    (mSeq : Fin T → KeySpace b) :
    (multiSessionKeyPMF T b hb).map (fun kSeq t ↦ mrOtpEncrypt b hb (mSeq t) (kSeq t)) =
      let _ : Nonempty (KeySpace b) := nonempty_keySpace hb
      PMF.uniformFintype (Fin T → KeySpace b) := by
  let _ : Nonempty (KeySpace b) := nonempty_keySpace hb
  let e : (Fin T → KeySpace b) ≃ (Fin T → KeySpace b) :=
    Equiv.piCongrRight fun t ↦ mrOtpEncryptEquivLeft b hb (mSeq t)
  have he :
      (fun kSeq (t : Fin T) ↦ mrOtpEncrypt b hb (mSeq t) (kSeq t)) = e :=
    funext fun kSeq ↦ funext fun t ↦ (mrOtpEncryptEquivLeft_apply b hb (mSeq t) (kSeq t)).symm
  rw [multiSessionKeyPMF, he]
  ext cSeq
  rw [PMF.map_apply, tsum_eq_single (e.symm cSeq)]
  · simp [PMF.uniformFintype_apply]
  · intro kSeq hk
    have hne : cSeq ≠ e kSeq := fun h ↦ hk (e.injective (by simp [← h]))
    simp [hne]

/-- Embed a base-independent binary plaintext tuple `m : Fin L → Fin 2` into `KeySpace b` for any
base sequence `b` satisfying `∀ i, 2 ≤ b i` (since `2 ≤ b_i` holds for all `b ∈ baseSpace L bMax`,
`Fin 2` is the canonical universal valid-plaintext alphabet independent of secret `B`). -/
def binToKeySpace {L : ℕ} {b : Fin L → ℕ} (hb : ∀ i, 2 ≤ b i)
    (m : Fin L → Fin 2) : KeySpace b :=
  fun i ↦ ⟨(m i).val, lt_of_lt_of_le (m i).isLt (hb i)⟩

/-- Definitional unfolding of `binToKeySpace`. -/
theorem binToKeySpace_def {L : ℕ} {b : Fin L → ℕ} (hb : ∀ i, 2 ≤ b i)
    (m : Fin L → Fin 2) :
    binToKeySpace hb m = fun i ↦ ⟨(m i).val, lt_of_lt_of_le (m i).isLt (hb i)⟩ := by rfl

/-- Coordinate value of `binToKeySpace`. -/
@[simp]
theorem binToKeySpace_val {L : ℕ} {b : Fin L → ℕ} (hb : ∀ i, 2 ≤ b i)
    (m : Fin L → Fin 2) (i : Fin L) :
    (binToKeySpace hb m i).val = (m i).val := by rfl

/-- Uniform expectation over `B ∈ baseSpace L bMax` and independent uniform keys `K_1, …, K_T`
for a base-independent plaintext sequence `mSeq : Fin T → Fin L → Fin 2` (`def:brp`, `def:bdp`). -/
noncomputable def brpUniformExpectation {L T : ℕ} (bMax : ℕ)
    (mSeq : Fin T → Fin L → Fin 2)
    (f : (Fin T → (Fin L → ℕ) × (Fin L → ℕ)) → (Fin L → ℕ) → ℝ) : ℝ :=
  if _hne : (baseSpace L bMax).Nonempty then
    ((baseSpace L bMax).card : ℝ)⁻¹ *
      ∑ b ∈ (baseSpace L bMax).attach,
        have hb2 : ∀ i, 2 ≤ b.1 i := fun i ↦ ((mem_baseSpace_iff.mp b.2) i).1
        have hbPos : ∀ i, 0 < b.1 i := fun i ↦ lt_of_lt_of_le Nat.zero_lt_two (hb2 i)
        let _ : Nonempty (KeySpace b.1) := nonempty_keySpace hbPos
        ((Fintype.card (Fin T → KeySpace b.1) : ℝ)⁻¹ *
          ∑ cSeq : Fin T → KeySpace b.1,
            f (toNatPairs (fun t ↦ binToKeySpace hb2 (mSeq t)) cSeq) b.1)
  else 0

/-- Definitional unfolding of `brpUniformExpectation`. -/
theorem brpUniformExpectation_def {L T : ℕ} (bMax : ℕ)
    (mSeq : Fin T → Fin L → Fin 2)
    (f : (Fin T → (Fin L → ℕ) × (Fin L → ℕ)) → (Fin L → ℕ) → ℝ) :
    brpUniformExpectation bMax mSeq f =
      if _hne : (baseSpace L bMax).Nonempty then
        ((baseSpace L bMax).card : ℝ)⁻¹ *
          ∑ b ∈ (baseSpace L bMax).attach,
            have hb2 : ∀ i, 2 ≤ b.1 i := fun i ↦ ((mem_baseSpace_iff.mp b.2) i).1
            have hbPos : ∀ i, 0 < b.1 i := fun i ↦ lt_of_lt_of_le Nat.zero_lt_two (hb2 i)
            let _ : Nonempty (KeySpace b.1) := nonempty_keySpace hbPos
            ((Fintype.card (Fin T → KeySpace b.1) : ℝ)⁻¹ *
              ∑ cSeq : Fin T → KeySpace b.1,
                f (toNatPairs (fun t ↦ binToKeySpace hb2 (mSeq t)) cSeq) b.1)
      else 0 := by rfl

/-- Average recovery probability of a randomized base-recovery algorithm `alg` (`def:brp`). -/
noncomputable def brpSuccessProb {L T : ℕ} (bMax : ℕ)
    (mSeq : Fin T → Fin L → Fin 2)
    (alg : (Fin T → (Fin L → ℕ) × (Fin L → ℕ)) → PMF (Fin L → ℕ)) : ℝ :=
  brpUniformExpectation bMax mSeq fun pairs b ↦ (alg pairs b).toReal

/-- Definitional unfolding of `brpSuccessProb`. -/
theorem brpSuccessProb_def {L T : ℕ} (bMax : ℕ)
    (mSeq : Fin T → Fin L → Fin 2)
    (alg : (Fin T → (Fin L → ℕ) × (Fin L → ℕ)) → PMF (Fin L → ℕ)) :
    brpSuccessProb bMax mSeq alg =
      brpUniformExpectation bMax mSeq fun pairs b ↦ (alg pairs b).toReal := by rfl

/-- Baseline `E[1 / |F_T|]` uniform-over-feasible-set recovery probability (`op:brp-hardness`). -/
noncomputable def brpFeasibleBaseline {L T : ℕ} (bMax : ℕ)
    (mSeq : Fin T → Fin L → Fin 2) : ℝ :=
  brpUniformExpectation bMax mSeq fun pairs _ ↦ ((feasibleBases bMax pairs).card : ℝ)⁻¹

/-- Definitional unfolding of `brpFeasibleBaseline`. -/
theorem brpFeasibleBaseline_def {L T : ℕ} (bMax : ℕ)
    (mSeq : Fin T → Fin L → Fin 2) :
    brpFeasibleBaseline bMax mSeq =
      brpUniformExpectation bMax mSeq fun pairs _ ↦
        ((feasibleBases bMax pairs).card : ℝ)⁻¹ := by rfl

/-- Base Distinguishing Problem (`def:bdp`) distinguishing advantage on `b'` vs true `b`. -/
noncomputable def bdpDistinguishingGap {L T : ℕ} (bMax : ℕ)
    (mSeq : Fin T → Fin L → Fin 2)
    (dist : (Fin T → (Fin L → ℕ) × (Fin L → ℕ)) → (Fin L → ℕ) → PMF Bool)
    (b' : Fin L → ℕ) : ℝ :=
  brpUniformExpectation bMax mSeq fun pairs b ↦
    |(dist pairs b true).toReal - (dist pairs b' true).toReal|

/-- Definitional unfolding of `bdpDistinguishingGap`. -/
theorem bdpDistinguishingGap_def {L T : ℕ} (bMax : ℕ)
    (mSeq : Fin T → Fin L → Fin 2)
    (dist : (Fin T → (Fin L → ℕ) × (Fin L → ℕ)) → (Fin L → ℕ) → PMF Bool)
    (b' : Fin L → ℕ) :
    bdpDistinguishingGap bMax mSeq dist b' =
      brpUniformExpectation bMax mSeq fun pairs b ↦
        |(dist pairs b true).toReal - (dist pairs b' true).toReal| := by rfl

/-! ### Section 8.6: Deterministic Query Model and Query Lower Bound -/

/-- Adaptive deterministic query decision tree (`def:query-model`) for the Base Recovery
Problem: at each internal node, the adversary queries a candidate `cand : Fin L → ℕ` and
branches on whether `cand = B`, terminating at a leaf outputting `guess : Fin L → ℕ`. -/
inductive QueryTree (L : ℕ) where
  | output (guess : Fin L → ℕ) : QueryTree L
  | query (cand : Fin L → ℕ) (onYes onNo : QueryTree L) : QueryTree L

/-- Output produced by `tree : QueryTree L` when the hidden base sequence is `b`. -/
def QueryTree.eval {L : ℕ} : QueryTree L → (Fin L → ℕ) → Fin L → ℕ
  | .output guess, _ => guess
  | .query cand onYes onNo, b => if cand = b then onYes.eval b else onNo.eval b

/-- Leaf evaluation rule for `QueryTree.eval`. -/
@[simp]
theorem QueryTree.eval_output {L : ℕ} (guess b : Fin L → ℕ) :
    (QueryTree.output guess).eval b = guess := by rfl

/-- Internal node evaluation rule for `QueryTree.eval`. -/
@[simp]
theorem QueryTree.eval_query {L : ℕ} (cand : Fin L → ℕ) (onYes onNo : QueryTree L)
    (b : Fin L → ℕ) :
    (QueryTree.query cand onYes onNo).eval b =
      if cand = b then onYes.eval b else onNo.eval b := by rfl

/-- Number of candidate queries executed by `tree : QueryTree L` on hidden base `b`. -/
def QueryTree.queryCount {L : ℕ} : QueryTree L → (Fin L → ℕ) → ℕ
  | .output _, _ => 0
  | .query cand onYes onNo, b => 1 + if cand = b then onYes.queryCount b else onNo.queryCount b

/-- Leaf query count equals `0`. -/
@[simp]
theorem QueryTree.queryCount_output {L : ℕ} (guess b : Fin L → ℕ) :
    (QueryTree.output guess).queryCount b = 0 := by rfl

/-- Internal node query count rule. -/
@[simp]
theorem QueryTree.queryCount_query {L : ℕ} (cand : Fin L → ℕ) (onYes onNo : QueryTree L)
    (b : Fin L → ℕ) :
    (QueryTree.query cand onYes onNo).queryCount b =
      1 + if cand = b then onYes.queryCount b else onNo.queryCount b := by rfl

/-- Worst-case number of queries made by `tree` over a finite candidate set `F`. -/
def QueryTree.worstCaseQueries {L : ℕ} (tree : QueryTree L)
    (F : Finset (Fin L → ℕ)) : ℕ :=
  F.sup tree.queryCount

/-- Definitional unfolding of `QueryTree.worstCaseQueries`. -/
theorem QueryTree.worstCaseQueries_def {L : ℕ} (tree : QueryTree L)
    (F : Finset (Fin L → ℕ)) :
    tree.worstCaseQueries F = F.sup tree.queryCount := by rfl

/-- Correctness of a deterministic query tree `tree` on a feasible candidate set `F`. -/
def QueryTree.CorrectOn {L : ℕ} (tree : QueryTree L) (F : Finset (Fin L → ℕ)) : Prop :=
  ∀ b ∈ F, tree.eval b = b

/-- Definitional unfolding of `QueryTree.CorrectOn`. -/
theorem QueryTree.correctOn_def {L : ℕ} (tree : QueryTree L) (F : Finset (Fin L → ℕ)) :
    tree.CorrectOn F ↔ ∀ b ∈ F, tree.eval b = b := by rfl

/-- Worst-case query lower bound (`thm:query-lower-bound`): every deterministic query tree
that identifies every `b ∈ F` requires at least `|F| - 1` queries in the worst case. -/
theorem thm_query_lower_bound {L : ℕ} (tree : QueryTree L) (F : Finset (Fin L → ℕ))
    (hcorr : tree.CorrectOn F) :
    F.card - 1 ≤ tree.worstCaseQueries F := by
  classical
  induction tree generalizing F with
  | output guess =>
    by_cases hcard : F.card ≤ 1
    · omega
    · push Not at hcard
      obtain ⟨b₁, hb₁, b₂, hb₂, hne⟩ := Finset.one_lt_card.mp hcard
      exact absurd ((hcorr b₁ hb₁).symm.trans (hcorr b₂ hb₂)) hne
  | query cand onYes onNo ihYes ihNo =>
    let F' := F.erase cand
    have hcorrNo : onNo.CorrectOn F' := by
      intro b hb
      have hmem : b ∈ F := Finset.mem_of_mem_erase hb
      have hne : cand ≠ b := (Finset.ne_of_mem_erase hb).symm
      have hev := hcorr b hmem
      rw [QueryTree.eval_query, ite_eq_right_iff.mpr fun h ↦ absurd h hne] at hev
      exact hev
    have hih := ihNo F' hcorrNo
    by_cases hneF' : F'.Nonempty
    · obtain ⟨b₀, hb₀, hmax⟩ := Finset.exists_max_image F' onNo.queryCount hneF'
      have hsup_le : onNo.worstCaseQueries F' ≤ onNo.queryCount b₀ :=
        Finset.sup_le fun b hb ↦ hmax b hb
      have hb₀F : b₀ ∈ F := Finset.mem_of_mem_erase hb₀
      have hcand_ne : cand ≠ b₀ := (Finset.ne_of_mem_erase hb₀).symm
      have hq_eq : (QueryTree.query cand onYes onNo).queryCount b₀ = 1 + onNo.queryCount b₀ := by
        rw [QueryTree.queryCount_query, ite_eq_right_iff.mpr fun h ↦ absurd h hcand_ne]
      have hq_le : 1 + onNo.queryCount b₀ ≤
          (QueryTree.query cand onYes onNo).worstCaseQueries F := by
        rw [← hq_eq]
        exact Finset.le_sup (f := (QueryTree.query cand onYes onNo).queryCount) hb₀F
      have herase_card : F.card - 1 ≤ F'.card := by
        change F.card - 1 ≤ (F.erase cand).card
        by_cases hcand : cand ∈ F
        · rw [Finset.card_erase_of_mem hcand]
        · rw [Finset.erase_eq_of_notMem hcand]; omega
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hneF'
      have hsub : F ⊆ {cand} := by
        intro b hb
        by_contra hbne
        have : b ∈ F' := Finset.mem_erase.mpr ⟨by simpa using hbne, hb⟩
        rw [hneF'] at this
        simp at this
      have hcard : F.card ≤ 1 := le_trans (Finset.card_le_card hsub) (by simp)
      omega

/-- Exhaustive sequential search decision tree testing candidates in `cands` one by one and
returning `fallback` if all queries answer negative. -/
def exhaustiveQueryTree {L : ℕ} : List (Fin L → ℕ) → (Fin L → ℕ) → QueryTree L
  | [], fallback => .output fallback
  | cand :: rest, fallback => .query cand (.output cand) (exhaustiveQueryTree rest fallback)

private lemma exhaustiveQueryTree_eval_of_mem {L : ℕ} (cands : List (Fin L → ℕ))
    (fallback b : Fin L → ℕ) (hb : b ∈ cands) :
    (exhaustiveQueryTree cands fallback).eval b = b := by
  classical
  induction cands with
  | nil => simp at hb
  | cons cand rest ih =>
    simp only [exhaustiveQueryTree, QueryTree.eval_query, QueryTree.eval_output]
    split_ifs with h
    · exact h
    · exact ih (List.mem_of_ne_of_mem (Ne.symm h) hb)

private lemma exhaustiveQueryTree_queryCount_le {L : ℕ} (cands : List (Fin L → ℕ))
    (fallback b : Fin L → ℕ) :
    (exhaustiveQueryTree cands fallback).queryCount b ≤ cands.length := by
  classical
  induction cands with
  | nil => simp [exhaustiveQueryTree]
  | cons cand rest ih =>
    simp only [exhaustiveQueryTree, QueryTree.queryCount_query, QueryTree.queryCount_output,
      List.length_cons]
    split_ifs <;> have := ih <;> omega

/-- Tightness of `thm_query_lower_bound`: for any nonempty finite set `F`, exhaustive query
search over `F` identifies every element of `F` in at most `|F| - 1` queries. -/
theorem query_upper_bound_exhaustive {L : ℕ} (F : Finset (Fin L → ℕ)) (hne : F.Nonempty) :
    ∃ tree : QueryTree L, tree.CorrectOn F ∧ tree.worstCaseQueries F ≤ F.card - 1 := by
  classical
  obtain ⟨b₀, hb₀⟩ := hne
  let F' := F.erase b₀
  refine ⟨exhaustiveQueryTree F'.toList b₀, ?_, ?_⟩
  · intro b hb
    by_cases hbb₀ : b = b₀
    · subst hbb₀
      induction F'.toList with
      | nil => simp [exhaustiveQueryTree]
      | cons cand rest ih =>
        simp only [exhaustiveQueryTree, QueryTree.eval_query, QueryTree.eval_output]
        split_ifs with h
        · exact h
        · exact ih
    · exact exhaustiveQueryTree_eval_of_mem F'.toList b₀ b
        (Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hbb₀, hb⟩))
  · refine Finset.sup_le fun b _ ↦ ?_
    calc
      (exhaustiveQueryTree F'.toList b₀).queryCount b ≤ F'.toList.length :=
        exhaustiveQueryTree_queryCount_le F'.toList b₀ b
      _ = F'.card := Finset.length_toList F'
      _ = F.card - 1 := Finset.card_erase_of_mem hb₀

/-- Conditional exponential regime of `thm:query-lower-bound`: when `2 ≤ bMax`, `F_T` is
nonempty, and at most `k` positions have observed digits `≥ 2`, `|F_T| ≥ (bMax - 1) ^ (L - k)`
and every correct query tree requires at least `(bMax - 1) ^ (L - k) - 1` queries in the
worst case. -/
theorem query_lower_bound_exponential {L T bMax k : ℕ} (hbMax : 2 ≤ bMax)
    (pairs : Fin T → (Fin L → ℕ) × (Fin L → ℕ))
    (hne : (feasibleBases bMax pairs).Nonempty)
    (hk : (Finset.univ.filter fun i : Fin L ↦
      ¬ ∀ t : Fin T, max ((pairs t).1 i) ((pairs t).2 i) < 2).card ≤ k)
    (tree : QueryTree L) (hcorr : tree.CorrectOn (feasibleBases bMax pairs)) :
    (bMax - 1) ^ (L - k) - 1 ≤ tree.worstCaseQueries (feasibleBases bMax pairs) := by
  classical
  obtain ⟨b₀, hb₀⟩ := hne
  obtain ⟨hb₀Range, hmax₀⟩ := mem_feasibleBases_iff.mp hb₀
  let U := Finset.univ.filter fun i : Fin L ↦
    ∀ t : Fin T, max ((pairs t).1 i) ((pairs t).2 i) < 2
  have hUcard : L - k ≤ U.card := by
    have hsum := Finset.card_filter_add_card_filter_not
      (fun i : Fin L ↦ ∀ t : Fin T, max ((pairs t).1 i) ((pairs t).2 i) < 2)
      (s := (Finset.univ : Finset (Fin L)))
    rw [Finset.card_univ, Fintype.card_fin] at hsum
    change U.card + _ = L at hsum
    omega
  have hfactor : ∀ i ∈ U, bMax - 1 ≤
      bMax + 1 - max 2 (1 + Finset.univ.sup fun t : Fin T ↦
        max ((pairs t).1 i) ((pairs t).2 i)) := by
    intro i hi
    have hlt2 : ∀ t : Fin T, max ((pairs t).1 i) ((pairs t).2 i) < 2 :=
      (Finset.mem_filter.mp hi).2
    have hsup : (Finset.univ.sup fun t : Fin T ↦ max ((pairs t).1 i) ((pairs t).2 i)) ≤ 1 :=
      Finset.sup_le fun t _ ↦ Nat.lt_succ_iff.mp (hlt2 t)
    omega
  have hcard_ge : (bMax - 1) ^ (L - k) ≤ (feasibleBases bMax pairs).card := by
    rw [card_feasibleBases]
    calc
      (bMax - 1) ^ (L - k) ≤ (bMax - 1) ^ U.card :=
        Nat.pow_le_pow_right (by omega) hUcard
      _ = ∏ _i ∈ U, (bMax - 1) := by rw [Finset.prod_const]
      _ ≤ ∏ i ∈ U, (bMax + 1 - max 2 (1 + Finset.univ.sup fun t : Fin T ↦
            max ((pairs t).1 i) ((pairs t).2 i))) :=
        Finset.prod_le_prod fun i hi ↦ hfactor i hi
      _ ≤ ∏ i ∈ (Finset.univ : Finset (Fin L)),
            (bMax + 1 - max 2 (1 + Finset.univ.sup fun t : Fin T ↦
              max ((pairs t).1 i) ((pairs t).2 i))) := by
        refine Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ U) fun i _ _ ↦ ?_
        have hsup_lt : (Finset.univ.sup fun t : Fin T ↦ max ((pairs t).1 i) ((pairs t).2 i)) <
            b₀ i := by
          rw [Finset.sup_lt_iff (lt_of_lt_of_le Nat.zero_lt_two (hb₀Range i).1)]
          exact fun t _ ↦ hmax₀ t i
        have hleMax : max 2 (1 + Finset.univ.sup fun t : Fin T ↦
            max ((pairs t).1 i) ((pairs t).2 i)) ≤ bMax :=
          max_le hbMax (le_trans (by omega : 1 + _ ≤ b₀ i) (hb₀Range i).2)
        omega
  exact le_trans (Nat.sub_le_sub_right hcard_ge 1)
    (thm_query_lower_bound tree (feasibleBases bMax pairs) hcorr)

/-- Worst-case realization illustrating why the exponential bound in `thm:query-lower-bound`
requires small digit constraints: if `T = 1` and the single plaintext has `(pairs 0).1 i = bMax - 1`
at every coordinate, then `|F_1| = 1` and `|F_1| - 1 = 0`. -/
theorem feasibleBases_eq_singleton_worst_case {L bMax : ℕ} (hbMax : 2 ≤ bMax)
    (pairs : Fin 1 → (Fin L → ℕ) × (Fin L → ℕ))
    (hm : ∀ i : Fin L, (pairs 0).1 i = bMax - 1)
    (hc : ∀ i : Fin L, (pairs 0).2 i < bMax) :
    feasibleBases bMax pairs = {fun _ ↦ bMax} := by
  ext b
  simp only [mem_feasibleBases_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨hbRange, hmax⟩
    ext i
    have h0 := hmax 0 i
    rw [hm i] at h0
    have hle : b i ≤ bMax := (hbRange i).2
    omega
  · rintro rfl
    refine ⟨fun _ ↦ ⟨hbMax, le_rfl⟩, fun t i ↦ ?_⟩
    have ht0 : t = 0 := Fin.eq_zero t
    subst ht0
    rw [hm i]
    exact max_lt (by dsimp; omega) (hc i)

end Papers.arxiv_2606_18526
