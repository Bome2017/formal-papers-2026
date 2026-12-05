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

public import Papers.arxiv_2606_09698.PosteriorMatchingOptimality

import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Channel Examples, Information-Maximization Separation, and Non-Vacuity Witnesses

This module formalizes Section 4 (`arXiv:2606.09698v1`, lines 490–495) and the Section 1
separation remark (`arXiv:2606.09698v1`, line 120) of Aolin Xu, *Optimal Feedback Communication
with Information Maximization and Distortion Minimization*, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2606.09698».kArySymmetricChannel` and
  `Papers.«arxiv-2606.09698».satisfiesTheorem3Conditions_kArySymmetricChannel`:
  the $k$-ary symmetric discrete memoryless channel with crossover probability $\varepsilon$,
  proving input identifiability ($\varepsilon \ne \frac{k-1}{k}$), uniform capacity-achieving input
  distribution, and compound symmetry of $\boldsymbol{K}$, together with Theorem 3 optimality and
  essential uniqueness corollaries.
* `Papers.«arxiv-2606.09698».kAryErasureChannel` and
  `Papers.«arxiv-2606.09698».satisfiesTheorem3Conditions_kAryErasureChannel`:
  the $k$-ary erasure discrete memoryless channel with erasure probability $\varepsilon \in [0, 1)$,
  proving all three conditions of Theorem 3 and its optimality/uniqueness corollaries.
* `Papers.«arxiv-2606.09698».exists_infoMaxEncoder_not_mmseOptimal`:
  explicit separation theorem (`arXiv:2606.09698v1`, line 120): even over a noiseless binary
  channel with continuous uniform source $W \sim \mathrm{Unif}([0, 1])$, there exists an
  information-maximizing encoder $\varphi \in \mathsf{\Phi}$ that fails to minimize step-1 MMSE.
* `Papers.«arxiv-2606.09698».exists_joint_intended_domain_witness`:
  joint non-vacuity witness instantiating all hypotheses of Theorem 3 simultaneously on a
  non-trivial $3$-ary symmetric channel and multi-step feedback horizon $n = 2$.

## Source correspondence

* Section 4 (`arXiv:2606.09698v1`, lines 490–495): `kArySymmetricChannel`,
  `satisfiesTheorem3Conditions_kArySymmetricChannel`, `kAryErasureChannel`,
  `satisfiesTheorem3Conditions_kAryErasureChannel`, and their Theorem 3 corollaries.
* Section 1 separation (`arXiv:2606.09698v1`, line 120): `exists_infoMaxEncoder_not_mmseOptimal`.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2606_09698

section KArySymmetricChannel

/-- Transition probability $P_{Y \mid X}(y \mid x)$ of the $k$-ary symmetric channel with total
crossover probability $\varepsilon$ (and $1$ when $k = 1$). -/
@[expose] noncomputable def kArySymmetricProb (k : ℕ) (ε : ℝ) (x y : Fin k) : ℝ :=
  if k = 1 then 1 else if y = x then 1 - ε else ε / ((k : ℝ) - 1)

lemma kArySymmetricProb_nonneg {k : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (x y : Fin k) :
    0 ≤ kArySymmetricProb k ε x y := by
  dsimp only [kArySymmetricProb]
  split_ifs with hk1 hyx
  · exact zero_le_one
  · exact sub_nonneg.mpr hε1
  · have hk2 : 2 ≤ k := by
      have hk0 : k ≠ 0 := Fin.pos x |>.ne'
      omega
    have hk_sub : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk2
      linarith
    exact div_nonneg hε0 hk_sub.le

private lemma sum_ite_eq_const {α : Type*} [Fintype α] [DecidableEq α] (x : α) (a b : ℝ) :
    ∑ i : α, (if i = x then a else b) = a + ((Fintype.card α : ℝ) - 1) * b := by
  have h : ∀ i : α, (if i = x then a else b) = (if i = x then a - b else 0) + b := fun i ↦ by
    split_ifs <;> ring
  simp [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_const, nsmul_eq_mul]
  ring

lemma sum_kArySymmetricProb {k : ℕ} [NeZero k] (ε : ℝ) (x : Fin k) :
    ∑ y : Fin k, kArySymmetricProb k ε x y = 1 := by
  dsimp only [kArySymmetricProb]
  split_ifs with hk1
  · subst hk1; simp
  · have hk2 : 2 ≤ k := by have := NeZero.ne k; omega
    have hk_sub : ((k : ℝ) - 1) ≠ 0 := by
      have : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk2
      linarith
    rw [sum_ite_eq_const, Fintype.card_fin]
    field_simp [hk_sub]
    ring

lemma sum_kArySymmetricProb_fst {k : ℕ} [NeZero k] (ε : ℝ) (y : Fin k) :
    ∑ x : Fin k, kArySymmetricProb k ε x y = 1 := by
  have hsym : ∀ x : Fin k, kArySymmetricProb k ε x y = kArySymmetricProb k ε y x := fun x ↦ by
    dsimp only [kArySymmetricProb]
    by_cases hk1 : k = 1
    · simp [hk1]
    · by_cases hxy : x = y
      · subst hxy; simp [hk1]
      · simp [hk1, hxy, Ne.symm hxy]
  simp_rw [hsym]
  exact sum_kArySymmetricProb ε y

/-- The **$k$-ary symmetric discrete memoryless channel** (`arXiv:2606.09698v1`, line 490) with
input/output alphabet `Fin k` and crossover probability $\varepsilon$. -/
@[expose] noncomputable def kArySymmetricChannel (k : ℕ) (ε : ℝ) :
    Kernel (Fin k) (Fin k) :=
  Kernel.ofFunOfCountable fun x ↦
    ∑ y : Fin k, ENNReal.ofReal (kArySymmetricProb k ε x y) • Measure.dirac y

lemma kArySymmetricChannel_apply (k : ℕ) (ε : ℝ) (x : Fin k) :
    kArySymmetricChannel k ε x =
      ∑ y : Fin k, ENNReal.ofReal (kArySymmetricProb k ε x y) • Measure.dirac y :=
  rfl

theorem isMarkovKernel_kArySymmetricChannel (k : ℕ) [NeZero k] {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    IsMarkovKernel (kArySymmetricChannel k ε) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  rw [kArySymmetricChannel_apply]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ kArySymmetricProb_nonneg hε0 hε1 x y),
    sum_kArySymmetricProb ε x, ENNReal.ofReal_one]

@[simp]
theorem kArySymmetricChannel_apply_singleton (k : ℕ) (ε : ℝ) (x y : Fin k) :
    kArySymmetricChannel k ε x {y} = ENNReal.ofReal (kArySymmetricProb k ε x y) := by
  rw [kArySymmetricChannel_apply]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single y]
  · simp [smul_apply]
  · intro z _ hzy
    rw [smul_apply, Measure.dirac_apply' z (measurableSet_singleton y),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.2 hzy) 1, smul_zero]
  · intro hy; exact absurd (Finset.mem_univ y) hy

@[simp]
theorem kArySymmetricChannel_real_singleton (k : ℕ) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (x y : Fin k) :
    (kArySymmetricChannel k ε x).real {y} = kArySymmetricProb k ε x y := by
  rw [Measure.real, kArySymmetricChannel_apply_singleton,
    ENNReal.toReal_ofReal (kArySymmetricProb_nonneg hε0 hε1 x y)]

/-- **Input identifiability of the $k$-ary symmetric channel**: holds whenever $k \ge 2$,
$\varepsilon \in [0, 1]$, and $\varepsilon \ne \frac{k-1}{k}$. -/
theorem isInputIdentifiableChannel_kArySymmetricChannel {k : ℕ} (hk : 2 ≤ k) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hε_ne : ε ≠ ((k : ℝ) - 1) / k) :
    IsInputIdentifiableChannel (kArySymmetricChannel k ε) := by
  have : NeZero k := ⟨by omega⟩
  have : IsMarkovKernel (kArySymmetricChannel k ε) :=
    isMarkovKernel_kArySymmetricChannel k hε0 hε1
  rw [isInputIdentifiableChannel_iff_singleton, Fintype.linearIndependent_iff]
  intro g hg
  have hk_ne1 : k ≠ 1 := by omega
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk_sub_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
    linarith
  let q : ℝ := ε / ((k : ℝ) - 1)
  let d : ℝ := 1 - ε - q
  have hrow : ∀ y : Fin k, d * g y + q * ∑ x : Fin k, g x = 0 := fun y ↦ by
    have h0 := congrFun hg y
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
    simp_rw [kArySymmetricChannel_real_singleton k hε0 hε1] at h0
    have hdecomp : ∑ x : Fin k, g x * kArySymmetricProb k ε x y =
        d * g y + q * ∑ x : Fin k, g x := by
      have hterm : ∀ x : Fin k, g x * kArySymmetricProb k ε x y =
          (if x = y then d * g y else 0) + g x * q := fun x ↦ by
        dsimp only [kArySymmetricProb, d, q]
        rw [ite_eq_right hk_ne1]
        by_cases hxy : x = y
        · subst hxy; simp; ring
        · have hyx : y ≠ x := Ne.symm hxy
          simp [hxy, hyx]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ y (fun _ ↦ d * g y),
        ite_eq_left (Finset.mem_univ y), ← Finset.sum_mul, mul_comm q]
    linarith
  have hsum_g : ∑ x : Fin k, g x = 0 := by
    have htot := Finset.sum_congr rfl (fun y (_ : y ∈ Finset.univ) ↦ hrow y)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Finset.sum_const_zero] at htot
    have hcoeff : d + (k : ℝ) * q = 1 := by
      dsimp only [d, q]
      field_simp [hk_sub_pos.ne']
      ring
    have hlin : (d + (k : ℝ) * q) * ∑ x : Fin k, g x = 0 := by linarith
    rw [hcoeff, one_mul] at hlin
    exact hlin
  have hd_ne : d ≠ 0 := by
    dsimp only [d, q]
    intro hd0
    apply hε_ne
    have h1 : (1 - ε) * ((k : ℝ) - 1) - ε = 0 := by
      have := congrArg (fun z ↦ z * ((k : ℝ) - 1)) hd0
      field_simp [hk_sub_pos.ne'] at this
      linarith
    field_simp [hk_pos.ne']
    linarith
  intro y
  have hy := hrow y
  rw [hsum_g, mul_zero, add_zero] at hy
  exact (mul_eq_zero.mp hy).resolve_left hd_ne

/-- Marginal output law of the $k$-ary symmetric channel under the uniform input distribution is
uniform. -/
theorem kArySymmetricChannel_compProd_uniformOn (k : ℕ) [NeZero k] {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    kArySymmetricChannel k ε ∘ₘ ProbabilityTheory.uniformOn (Set.univ : Set (Fin k)) =
      ProbabilityTheory.uniformOn (Set.univ : Set (Fin k)) := by
  let unif := ProbabilityTheory.uniformOn (Set.univ : Set (Fin k))
  have : IsMarkovKernel (kArySymmetricChannel k ε) :=
    isMarkovKernel_kArySymmetricChannel k hε0 hε1
  ext s _
  have hunif_s : ∀ y : Fin k, unif {y} = (k : ℝ≥0∞)⁻¹ := fun y ↦ by
    simp [unif, ProbabilityTheory.uniformOn_univ]
  have hcomp_y : ∀ y : Fin k, (kArySymmetricChannel k ε ∘ₘ unif) {y} = (k : ℝ≥0∞)⁻¹ := fun y ↦ by
    rw [Measure.bind_apply (measurableSet_singleton y) (Kernel.aemeasurable _), lintegral_fintype]
    simp_rw [hunif_s, kArySymmetricChannel_apply_singleton]
    rw [← Finset.sum_mul,
      ← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ kArySymmetricProb_nonneg hε0 hε1 x y),
      sum_kArySymmetricProb_fst ε y, ENNReal.ofReal_one, one_mul]
  classical
  let S : Finset (Fin k) := Finset.univ.filter (· ∈ s)
  have hs_eq : s = ⋃ y ∈ S, ({y} : Set (Fin k)) := by
    ext y; simp [S]
  have hdisj : Set.PairwiseDisjoint (↑S : Set (Fin k)) (fun y : Fin k ↦ ({y} : Set (Fin k))) :=
    fun _ _ _ _ hne ↦ Set.disjoint_singleton.2 hne
  conv_lhs => rw [hs_eq]
  conv_rhs => rw [hs_eq]
  rw [measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_singleton _),
    measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_singleton _)]
  exact Finset.sum_congr rfl fun y _ ↦ (hcomp_y y).trans (hunif_s y).symm

/-- **Uniform capacity-achieving input for the $k$-ary symmetric channel**: the uniform
distribution on `Fin k` achieves `channelCapacity (kArySymmetricChannel k ε)`. -/
theorem isCapacityAchieving_kArySymmetricChannel_uniformOn {k : ℕ} (hk : 2 ≤ k) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    IsCapacityAchieving (kArySymmetricChannel k ε)
      (ProbabilityTheory.uniformOn (Set.univ : Set (Fin k))) := by
  have : NeZero k := ⟨by omega⟩
  let κ := kArySymmetricChannel k ε
  let unif := ProbabilityTheory.uniformOn (Set.univ : Set (Fin k))
  have : IsMarkovKernel κ := isMarkovKernel_kArySymmetricChannel k hε0 hε1
  have hk_ne1 : k ≠ 1 := by omega
  have hunif_y : ∀ y : Fin k, unif {y} = (k : ℝ≥0∞)⁻¹ := fun y ↦ by
    simp [unif, ProbabilityTheory.uniformOn_univ]
  have hunif_ne : ∀ y : Fin k, unif {y} ≠ 0 := fun y ↦ by
    rw [hunif_y]; exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top k)
  let c_real : ℝ :=
    (klFun ((k : ℝ) * (1 - ε)) + ((k : ℝ) - 1) * klFun ((k : ℝ) * (ε / ((k : ℝ) - 1)))) *
      (k : ℝ)⁻¹
  let c : ℝ≥0∞ := ENNReal.ofReal c_real
  have hkl_const : ∀ x : Fin k, klDiv (κ x) (κ ∘ₘ unif) = c := fun x ↦ by
    rw [kArySymmetricChannel_compProd_uniformOn k hε0 hε1,
      TauCeti.klDiv_eq_sum_klFun_singleton hunif_ne]
    have hterm : ∀ y : Fin k,
        ENNReal.ofReal (klFun ((κ x {y} / unif {y}).toReal)) * unif {y} =
          ENNReal.ofReal (klFun ((k : ℝ) * kArySymmetricProb k ε x y) * (k : ℝ)⁻¹) := fun y ↦ by
      rw [kArySymmetricChannel_apply_singleton, hunif_y, ENNReal.div_eq_inv_mul, inv_inv,
        mul_comm (k : ℝ≥0∞), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (kArySymmetricProb_nonneg hε0 hε1 x y),
        ENNReal.toReal_natCast, mul_comm (kArySymmetricProb k ε x y),
        ENNReal.ofReal_mul (klFun_nonneg (mul_nonneg (Nat.cast_nonneg k)
          (kArySymmetricProb_nonneg hε0 hε1 x y))),
        ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (by omega)), ENNReal.ofReal_natCast]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ mul_nonneg (klFun_nonneg
      (mul_nonneg (Nat.cast_nonneg k) (kArySymmetricProb_nonneg hε0 hε1 x y))) (by positivity))]
    congr 1
    dsimp only [c_real, kArySymmetricProb]
    have hite : ∀ y : Fin k,
        klFun ((k : ℝ) * (if k = 1 then 1 else if y = x then 1 - ε else ε / ((k : ℝ) - 1))) =
          if y = x then klFun ((k : ℝ) * (1 - ε))
          else klFun ((k : ℝ) * (ε / ((k : ℝ) - 1))) := fun y ↦ by
      rw [ite_eq_right hk_ne1]
      split_ifs <;> rfl
    simp_rw [hite]
    rw [← Finset.sum_mul, sum_ite_eq_const, Fintype.card_fin]
  have htopsoe := (achieves_capacity_iff_klDiv_le_and_ae_eq (κ := κ) (μ_star := unif)
    (c := c) ENNReal.ofReal_ne_top).2
    ⟨fun x ↦ le_of_eq (hkl_const x), Eventually.of_forall hkl_const⟩
  exact isCapacityAchieving_iff_forall_le.2
    ⟨inferInstance, fun ν hν ↦ (htopsoe.2 ν hν).trans_eq htopsoe.1.symm⟩

/-- **Compound symmetry of $\boldsymbol{K}$ for the $k$-ary symmetric channel**: the channel
information matrix at the uniform input distribution has constant diagonal entries and constant
off-diagonal entries. -/
theorem hasEqualDiagAndOffDiag_channelInfoMatrix_kArySymmetricChannel {k : ℕ} (hk : 2 ≤ k)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    HasEqualDiagAndOffDiag (channelInfoMatrix (kArySymmetricChannel k ε)
      (ProbabilityTheory.uniformOn (Set.univ : Set (Fin k)))) := by
  have : NeZero k := ⟨by omega⟩
  let κ := kArySymmetricChannel k ε
  let unif := ProbabilityTheory.uniformOn (Set.univ : Set (Fin k))
  have : IsMarkovKernel κ := isMarkovKernel_kArySymmetricChannel k hε0 hε1
  have hk_ne1 : k ≠ 1 := by omega
  have hmarg : ∀ y : Fin k, (κ ∘ₘ unif).real {y} = (k : ℝ)⁻¹ := fun y ↦ by
    rw [kArySymmetricChannel_compProd_uniformOn k hε0 hε1]
    simp [measureReal_def, ProbabilityTheory.uniformOn_univ]
  let q : ℝ := ε / ((k : ℝ) - 1)
  have hentry : ∀ i j : Fin k, channelInfoMatrix κ unif i j =
      if i = j then
        ((1 - ε) ^ 2 + ((k : ℝ) - 1) * q ^ 2) * (k : ℝ)
      else
        (2 * (1 - ε) * q + ((k : ℝ) - 2) * q ^ 2) * (k : ℝ) := fun i j ↦ by
    rw [channelInfoMatrix_apply]
    have hterm_ratio : ∀ y : Fin k,
        (κ i).real {y} * (κ j).real {y} / (κ ∘ₘ unif).real {y} =
          kArySymmetricProb k ε i y * kArySymmetricProb k ε j y * (k : ℝ) := fun y ↦ by
      rw [kArySymmetricChannel_real_singleton k hε0 hε1,
        kArySymmetricChannel_real_singleton k hε0 hε1, hmarg y, div_inv_eq_mul]
    simp_rw [hterm_ratio, ← Finset.sum_mul]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl]
      congr 1
      have hterm : ∀ y : Fin k, kArySymmetricProb k ε i y * kArySymmetricProb k ε i y =
          if y = i then (1 - ε) ^ 2 else q ^ 2 := fun y ↦ by
        simp only [kArySymmetricProb, ite_eq_right hk_ne1]
        by_cases hyi : y = i
        · subst hyi; simp [sq]
        · simp [hyi, q, sq]
      simp_rw [hterm]
      rw [sum_ite_eq_const, Fintype.card_fin]
    · rw [ite_eq_right hij]
      congr 1
      have hterm : ∀ y : Fin k, kArySymmetricProb k ε i y * kArySymmetricProb k ε j y =
          (if y = i then (1 - ε) * q - q ^ 2 else 0) +
            (if y = j then (1 - ε) * q - q ^ 2 else 0) + q ^ 2 := fun y ↦ by
        simp only [kArySymmetricProb, ite_eq_right hk_ne1]
        by_cases hyi : y = i
        · subst hyi; simp [hij, q]
        · by_cases hyj : y = j
          · subst hyj; simp [hyi, q]; ring
          · simp [hyi, hyj, q, sq]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_ite_eq' Finset.univ i (fun _ ↦ (1 - ε) * q - q ^ 2),
        Finset.sum_ite_eq' Finset.univ j (fun _ ↦ (1 - ε) * q - q ^ 2),
        ite_eq_left (Finset.mem_univ i), ite_eq_left (Finset.mem_univ j), Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
  rw [hasEqualDiagAndOffDiag_iff]
  refine ⟨fun i j ↦ ?_, fun i₁ j₁ i₂ j₂ h1 h2 ↦ ?_⟩
  · rw [hentry i i, hentry j j, ite_eq_left rfl, ite_eq_left rfl]
  · rw [hentry i₁ j₁, hentry i₂ j₂, ite_eq_right h1, ite_eq_right h2]

/-- **Section 4 verification for the $k$-ary symmetric channel (`arXiv:2606.09698v1`, line 490)**:
every $k$-ary symmetric channel with $k \ge 2$, $\varepsilon \in [0, 1]$, and
$\varepsilon \ne \frac{k-1}{k}$ satisfies all three conditions of Theorem 3. -/
theorem satisfiesTheorem3Conditions_kArySymmetricChannel {k : ℕ} (hk : 2 ≤ k) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hε_ne : ε ≠ ((k : ℝ) - 1) / k) :
    SatisfiesTheorem3Conditions (kArySymmetricChannel k ε) := by
  have : NeZero k := ⟨by omega⟩
  rw [satisfiesTheorem3Conditions_iff]
  exact ⟨isInputIdentifiableChannel_kArySymmetricChannel hk hε0 hε1 hε_ne,
    isCapacityAchieving_kArySymmetricChannel_uniformOn hk hε0 hε1,
    hasEqualDiagAndOffDiag_channelInfoMatrix_kArySymmetricChannel hk hε0 hε1⟩

/-- **Theorem 3 sufficiency for the $k$-ary symmetric channel**: any permuted posterior matching
encoder is information-maximizing and step-$t$ MMSE-optimal. -/
theorem permutedPosteriorMatching_isInfoMaxMMSEOptimal_kArySymmetric {k n : ℕ} (hk : 2 ≤ k)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hε_ne : ε ≠ ((k : ℝ) - 1) / k)
    (μW : Measure ℝ) [IsProbabilityMeasure μW] [NullSingletonClass μW] (hw2 : MemLp id 2 μW)
    (σ : (t : Fin n) → (Fin t.1 → Fin k) → Equiv.Perm (Fin k)) (t : Fin n) :
    have : NeZero k := ⟨by omega⟩
    IsInfoMaxMMSEOptimal μW (kArySymmetricChannel k ε) id
      (permutedPosteriorMatchingEncoder μW (kArySymmetricChannel k ε) σ)
      (measurable_permutedPosteriorMatchingEncoder μW (kArySymmetricChannel k ε) σ) t := by
  have : NeZero k := ⟨by omega⟩
  have : IsMarkovKernel (kArySymmetricChannel k ε) :=
    isMarkovKernel_kArySymmetricChannel k hε0 hε1
  exact permutedPosteriorMatching_isInfoMaxMMSEOptimal μW hw2 (kArySymmetricChannel k ε)
    (satisfiesTheorem3Conditions_kArySymmetricChannel hk hε0 hε1 hε_ne) σ t

/-- **Theorem 3 canonical posterior matching optimality for the $k$-ary symmetric channel**. -/
theorem posteriorMatching_isInfoMaxMMSEOptimal_kArySymmetric {k n : ℕ} (hk : 2 ≤ k)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hε_ne : ε ≠ ((k : ℝ) - 1) / k)
    (μW : Measure ℝ) [IsProbabilityMeasure μW] [NullSingletonClass μW] (hw2 : MemLp id 2 μW)
    (t : Fin n) :
    have : NeZero k := ⟨by omega⟩
    IsInfoMaxMMSEOptimal μW (kArySymmetricChannel k ε) id
      (posteriorMatchingEncoder μW (kArySymmetricChannel k ε))
      (measurable_posteriorMatchingEncoder μW (kArySymmetricChannel k ε)) t := by
  have : NeZero k := ⟨by omega⟩
  have : IsMarkovKernel (kArySymmetricChannel k ε) :=
    isMarkovKernel_kArySymmetricChannel k hε0 hε1
  exact posteriorMatching_isInfoMaxMMSEOptimal μW hw2 (kArySymmetricChannel k ε)
    (satisfiesTheorem3Conditions_kArySymmetricChannel hk hε0 hε1 hε_ne) t

/-- **Theorem 3 essential uniqueness for the $k$-ary symmetric channel**: every optimal encoder
sequence agrees almost surely at step $t$ with a history-permuted posterior matching step. -/
theorem ae_eq_permutedPosteriorMatchingStep_of_isInfoMaxMMSEOptimal_kArySymmetric {k n : ℕ}
    (hk : 2 ≤ k) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hε_ne : ε ≠ ((k : ℝ) - 1) / k)
    (μW : Measure ℝ) [IsProbabilityMeasure μW] [NullSingletonClass μW] (hw2 : MemLp id 2 μW)
    (φ : EncoderSeq ℝ (Fin k) (Fin k) n) (hφ : IsMeasurableEncoderSeq φ) (t : Fin n)
    (hopt : IsInfoMaxMMSEOptimal μW (kArySymmetricChannel k ε) id φ hφ t) :
    have : NeZero k := ⟨by omega⟩
    ∃ σ_y : (Fin t.1 → Fin k) → Equiv.Perm (Fin k),
      ∀ᵐ ω ∂feedbackMeasure μW (kArySymmetricChannel k ε) φ hφ,
        ω.2.1 t = permutedPosteriorMatchingStep (σ_y (outputPrefix (fun i ω' ↦ ω'.2.2 i) t ω))
          (conditionalPosteriorLaw μW (kArySymmetricChannel k ε) t.1
            (prefixEncoder φ t.1 t.2.le) (outputPrefix (fun i ω' ↦ ω'.2.2 i) t ω)) ω.1 := by
  have : NeZero k := ⟨by omega⟩
  have : IsMarkovKernel (kArySymmetricChannel k ε) :=
    isMarkovKernel_kArySymmetricChannel k hε0 hε1
  exact ae_eq_permutedPosteriorMatchingStep_of_isInfoMaxMMSEOptimal μW hw2
    (kArySymmetricChannel k ε)
    (satisfiesTheorem3Conditions_kArySymmetricChannel hk hε0 hε1 hε_ne) φ hφ t hopt

end KArySymmetricChannel

section KAryErasureChannel

/-- Transition probability $P_{Y \mid X}(y \mid x)$ of the $k$-ary erasure channel with erasure
probability $\varepsilon$, where `Fin.last k` represents the erasure symbol. -/
@[expose] noncomputable def kAryErasureProb (k : ℕ) (ε : ℝ) (x : Fin k) (y : Fin (k + 1)) : ℝ :=
  if y = x.castSucc then 1 - ε else if y = Fin.last k then ε else 0

lemma kAryErasureProb_nonneg {k : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (x : Fin k) (y : Fin (k + 1)) :
    0 ≤ kAryErasureProb k ε x y := by
  dsimp only [kAryErasureProb]
  split_ifs
  · exact sub_nonneg.mpr hε1
  · exact hε0
  · exact le_rfl

lemma sum_kAryErasureProb (k : ℕ) (ε : ℝ) (x : Fin k) :
    ∑ y : Fin (k + 1), kAryErasureProb k ε x y = 1 := by
  rw [Fin.sum_univ_castSucc]
  have hcast : ∀ i : Fin k, kAryErasureProb k ε x i.castSucc = if i = x then 1 - ε else 0 :=
    fun i ↦ by
      dsimp only [kAryErasureProb]
      simp only [Fin.castSucc_inj, Fin.castSucc_ne_last, ↓reduceIte]
  have hlast : kAryErasureProb k ε x (Fin.last k) = ε := by
    dsimp only [kAryErasureProb]
    simp [Ne.symm (Fin.castSucc_ne_last x)]
  simp_rw [hcast, hlast]
  rw [Finset.sum_ite_eq' Finset.univ x (fun _ ↦ 1 - ε), ite_eq_left (Finset.mem_univ x)]
  ring

/-- The **$k$-ary erasure discrete memoryless channel** (`arXiv:2606.09698v1`, line 490) with
input alphabet `Fin k`, output alphabet `Fin (k + 1)` (`Fin.last k` = erasure), and erasure
probability $\varepsilon$. -/
@[expose] noncomputable def kAryErasureChannel (k : ℕ) (ε : ℝ) :
    Kernel (Fin k) (Fin (k + 1)) :=
  Kernel.ofFunOfCountable fun x ↦
    ∑ y : Fin (k + 1), ENNReal.ofReal (kAryErasureProb k ε x y) • Measure.dirac y

lemma kAryErasureChannel_apply (k : ℕ) (ε : ℝ) (x : Fin k) :
    kAryErasureChannel k ε x =
      ∑ y : Fin (k + 1), ENNReal.ofReal (kAryErasureProb k ε x y) • Measure.dirac y :=
  rfl

theorem isMarkovKernel_kAryErasureChannel (k : ℕ) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    IsMarkovKernel (kAryErasureChannel k ε) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  rw [kAryErasureChannel_apply]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ kAryErasureProb_nonneg hε0 hε1 x y),
    sum_kAryErasureProb k ε x, ENNReal.ofReal_one]

@[simp]
theorem kAryErasureChannel_apply_singleton (k : ℕ) (ε : ℝ)
    (x : Fin k) (y : Fin (k + 1)) :
    kAryErasureChannel k ε x {y} = ENNReal.ofReal (kAryErasureProb k ε x y) := by
  rw [kAryErasureChannel_apply]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single y]
  · simp [smul_apply]
  · intro z _ hzy
    rw [smul_apply, Measure.dirac_apply' z (measurableSet_singleton y),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.2 hzy) 1, smul_zero]
  · intro hy; exact absurd (Finset.mem_univ y) hy

@[simp]
theorem kAryErasureChannel_real_singleton (k : ℕ) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (x : Fin k) (y : Fin (k + 1)) :
    (kAryErasureChannel k ε x).real {y} = kAryErasureProb k ε x y := by
  rw [Measure.real, kAryErasureChannel_apply_singleton,
    ENNReal.toReal_ofReal (kAryErasureProb_nonneg hε0 hε1 x y)]

/-- **Input identifiability of the $k$-ary erasure channel**: holds for all $k \in \mathbb{N}$
and $\varepsilon \in [0, 1)$. -/
theorem isInputIdentifiableChannel_kAryErasureChannel (k : ℕ) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    IsInputIdentifiableChannel (kAryErasureChannel k ε) := by
  have : IsMarkovKernel (kAryErasureChannel k ε) :=
    isMarkovKernel_kAryErasureChannel k hε0 hε1.le
  rw [isInputIdentifiableChannel_iff_singleton, Fintype.linearIndependent_iff]
  intro g hg x₀
  have h0 := congrFun hg x₀.castSucc
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    kAryErasureChannel_real_singleton k hε0 hε1.le] at h0
  have hterm : ∀ x : Fin k, g x * kAryErasureProb k ε x x₀.castSucc =
      if x = x₀ then g x₀ * (1 - ε) else 0 := fun x ↦ by
    dsimp only [kAryErasureProb]
    simp only [Fin.castSucc_inj, Fin.castSucc_ne_last, ↓reduceIte]
    by_cases hx : x = x₀
    · subst hx; simp
    · simp [hx, Ne.symm hx]
  rw [Finset.sum_congr rfl fun x _ ↦ hterm x,
    Finset.sum_ite_eq' Finset.univ x₀ (fun _ ↦ g x₀ * (1 - ε)),
    ite_eq_left (Finset.mem_univ x₀)] at h0
  exact (mul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr (ne_of_gt hε1))

/-- **Uniform capacity-achieving input for the $k$-ary erasure channel**: the uniform distribution
on `Fin k` achieves `channelCapacity (kAryErasureChannel k ε)` for all $\varepsilon \in [0, 1)$. -/
theorem isCapacityAchieving_kAryErasureChannel_uniformOn (k : ℕ) [NeZero k] {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    IsCapacityAchieving (kAryErasureChannel k ε)
      (ProbabilityTheory.uniformOn (Set.univ : Set (Fin k))) := by
  let κ := kAryErasureChannel k ε
  let unif := ProbabilityTheory.uniformOn (Set.univ : Set (Fin k))
  have : IsMarkovKernel κ := isMarkovKernel_kAryErasureChannel k hε0 hε1.le
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  have hunif_x : ∀ x : Fin k, unif {x} = (k : ℝ≥0∞)⁻¹ := fun x ↦ by
    simp [unif, ProbabilityTheory.uniformOn_univ]
  have hmarg_cast : ∀ x₀ : Fin k,
      (κ ∘ₘ unif) {x₀.castSucc} = (k : ℝ≥0∞)⁻¹ * ENNReal.ofReal (1 - ε) := fun x₀ ↦ by
    rw [Measure.bind_apply (measurableSet_singleton x₀.castSucc) (Kernel.aemeasurable _),
      lintegral_fintype]
    have hterm : ∀ x : Fin k, κ x {x₀.castSucc} * unif {x} =
        if x = x₀ then (k : ℝ≥0∞)⁻¹ * ENNReal.ofReal (1 - ε) else 0 := fun x ↦ by
      rw [mul_comm, hunif_x, kAryErasureChannel_apply_singleton]
      dsimp only [kAryErasureProb]
      simp only [Fin.castSucc_inj, Fin.castSucc_ne_last, ↓reduceIte]
      by_cases hx : x = x₀
      · subst hx; simp
      · simp [hx, Ne.symm hx]
    rw [Finset.sum_congr rfl fun x _ ↦ hterm x,
      Finset.sum_ite_eq' Finset.univ x₀ (fun _ ↦ (k : ℝ≥0∞)⁻¹ * ENNReal.ofReal (1 - ε)),
      ite_eq_left (Finset.mem_univ x₀)]
  have hmarg_last : (κ ∘ₘ unif) {Fin.last k} = ENNReal.ofReal ε := by
    rw [Measure.bind_apply (measurableSet_singleton (Fin.last k)) (Kernel.aemeasurable _),
      lintegral_fintype]
    have hterm : ∀ x : Fin k, κ x {Fin.last k} * unif {x} =
        (k : ℝ≥0∞)⁻¹ * ENNReal.ofReal ε := fun x ↦ by
      rw [mul_comm, hunif_x, kAryErasureChannel_apply_singleton]
      dsimp only [kAryErasureProb]
      rw [ite_eq_right (Ne.symm (Fin.castSucc_ne_last x)), ite_eq_left rfl]
    rw [Finset.sum_congr rfl fun x _ ↦ hterm x,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne k))
        (ENNReal.natCast_ne_top k), one_mul]
  let c_real : ℝ := (1 - ε) * Real.log (k : ℝ)
  let c : ℝ≥0∞ := ENNReal.ofReal c_real
  have hkl_const : ∀ x : Fin k, klDiv (κ x) (κ ∘ₘ unif) = c := fun x ↦ by
    rcases eq_or_lt_of_le hε0 with rfl | hε_pos
    · have hdirac : κ x = Measure.dirac x.castSucc := by
        ext s _
        rw [kAryErasureChannel_apply]
        simp only [FunLike.coe_sum, Finset.sum_apply]
        rw [Fin.sum_univ_castSucc, Finset.sum_eq_single x]
        · dsimp only [kAryErasureProb]
          simp [Ne.symm (Fin.castSucc_ne_last x)]
        · intro i _ hix
          dsimp only [kAryErasureProb]
          simp [Fin.castSucc_inj, Fin.castSucc_ne_last, hix]
        · intro hx; exact absurd (Finset.mem_univ x) hx
      have hac : Measure.dirac x.castSucc ≪ (κ ∘ₘ unif) :=
        Measure.AbsolutelyContinuous.mk fun s _ h0 ↦ by
          by_cases hx : x.castSucc ∈ s
          · exfalso
            have hle := measure_mono (Set.singleton_subset_iff.mpr hx) |>.trans h0.le
            have hne : (κ ∘ₘ unif) {x.castSucc} ≠ 0 := by
              rw [hmarg_cast x]
              simp [ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top k)]
            exact hne (le_antisymm hle bot_le)
          · simp [hx]
      rw [hdirac, klDiv_eq_lintegral_klFun_of_ac hac, lintegral_fintype, Fin.sum_univ_castSucc]
      have hcast_term : ∀ i : Fin k,
          ENNReal.ofReal (klFun (((Measure.dirac x.castSucc).rnDeriv (κ ∘ₘ unif)
            i.castSucc).toReal)) * (κ ∘ₘ unif) {i.castSucc} =
          ENNReal.ofReal (if i = x then klFun (k : ℝ) else 1) * (k : ℝ≥0∞)⁻¹ := fun i ↦ by
        have hne_i : (κ ∘ₘ unif) {i.castSucc} ≠ 0 := by
          rw [hmarg_cast i]
          simp [ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top k)]
        rw [Measure.rnDeriv_eq_measure_singleton_div hne_i (measure_ne_top _ _),
          hmarg_cast i, sub_zero, ENNReal.ofReal_one, mul_one]
        congr 2
        by_cases hix : i = x
        · subst hix
          rw [ite_eq_left rfl, Measure.dirac_apply_of_mem (Set.mem_singleton _),
            one_div, inv_inv, ENNReal.toReal_natCast]
        · rw [ite_eq_right hix,
            Measure.dirac_apply' x.castSucc (measurableSet_singleton _),
            Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr
              (Fin.castSucc_inj.not.mpr (Ne.symm hix))) 1,
            ENNReal.zero_div, ENNReal.toReal_zero, klFun_zero]
      have hlast_term :
          ENNReal.ofReal (klFun (((Measure.dirac x.castSucc).rnDeriv (κ ∘ₘ unif)
            (Fin.last k)).toReal)) * (κ ∘ₘ unif) {Fin.last k} = 0 := by
        rw [hmarg_last, ENNReal.ofReal_zero, mul_zero]
      rw [Finset.sum_congr rfl fun i _ ↦ hcast_term i, hlast_term, add_zero]
      calc ∑ i : Fin k, ENNReal.ofReal (if i = x then klFun (k : ℝ) else 1) * (k : ℝ≥0∞)⁻¹
          = ENNReal.ofReal (klFun (k : ℝ)) * (k : ℝ≥0∞)⁻¹ +
              ∑ y ∈ Finset.univ.erase x, ENNReal.ofReal 1 * (k : ℝ≥0∞)⁻¹ := by
            rw [← Finset.add_sum_erase Finset.univ
              (fun i : Fin k ↦ ENNReal.ofReal (if i = x then klFun (k : ℝ) else 1) *
                (k : ℝ≥0∞)⁻¹) (Finset.mem_univ x), ite_eq_left rfl]
            refine congrArg (ENNReal.ofReal (klFun (k : ℝ)) * (k : ℝ≥0∞)⁻¹ + ·)
              (Finset.sum_congr rfl fun y hy ↦ by
                rw [ite_eq_right (Finset.ne_of_mem_erase hy)])
        _ = ENNReal.ofReal (klFun (k : ℝ)) * (k : ℝ≥0∞)⁻¹ +
              (1 - (k : ℝ≥0∞)⁻¹) := by
            simp_rw [ENNReal.ofReal_one, one_mul]
            congr 1
            have htot : (k : ℝ≥0∞)⁻¹ +
                ∑ _ ∈ Finset.univ.erase x, (k : ℝ≥0∞)⁻¹ = 1 := by
              rw [Finset.add_sum_erase Finset.univ (fun _ : Fin k ↦ (k : ℝ≥0∞)⁻¹)
                (Finset.mem_univ x), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne k))
                  (ENNReal.natCast_ne_top k)]
            rw [add_comm] at htot
            exact ENNReal.eq_sub_of_add_eq
              (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (NeZero.ne k))) htot
        _ = c := by
            have hkl_nonneg : 0 ≤ (k : ℝ) * Real.log k + 1 - k := by
              have := klFun_nonneg hk_pos.le; rw [klFun_apply] at this; exact this
            have hk_inv_le : (k : ℝ)⁻¹ ≤ 1 :=
              inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (NeZero.pos k))
            rw [klFun_apply, ← ENNReal.ofReal_natCast k, ← ENNReal.ofReal_inv_of_pos hk_pos,
              ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by positivity),
              ← ENNReal.ofReal_mul hkl_nonneg,
              ← ENNReal.ofReal_add (mul_nonneg hkl_nonneg (by positivity))
                (sub_nonneg.mpr hk_inv_le)]
            congr 1
            dsimp only [c_real]
            field_simp [hk_pos.ne']
            ring
    · have hmarg_ne : ∀ y : Fin (k + 1), (κ ∘ₘ unif) {y} ≠ 0 := fun y ↦ by
        refine Fin.lastCases ?_ (fun x₀ ↦ ?_) y
        · rw [hmarg_last]; exact (ENNReal.ofReal_pos.mpr hε_pos).ne'
        · rw [hmarg_cast x₀]
          exact mul_ne_zero (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top k))
            (ENNReal.ofReal_pos.mpr (sub_pos.mpr hε1)).ne'
      rw [TauCeti.klDiv_eq_sum_klFun_singleton hmarg_ne, Fin.sum_univ_castSucc]
      have hcast_term : ∀ i : Fin k,
          ENNReal.ofReal (klFun ((κ x {i.castSucc} / (κ ∘ₘ unif) {i.castSucc}).toReal)) *
            (κ ∘ₘ unif) {i.castSucc} =
          ENNReal.ofReal ((if i = x then klFun (k : ℝ) else 1) *
            ((k : ℝ)⁻¹ * (1 - ε))) := fun i ↦ by
        have hmarg_i : (κ ∘ₘ unif) {i.castSucc} = ENNReal.ofReal ((k : ℝ)⁻¹ * (1 - ε)) := by
          rw [hmarg_cast i, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_inv_of_pos hk_pos, ENNReal.ofReal_natCast]
        rw [kAryErasureChannel_apply_singleton, hmarg_cast i]
        dsimp only [kAryErasureProb]
        simp only [Fin.castSucc_inj, Fin.castSucc_ne_last, ↓reduceIte]
        by_cases hix : i = x
        · subst hix
          have h1ε_ne : ENNReal.ofReal (1 - ε) ≠ 0 :=
            (ENNReal.ofReal_pos.mpr (sub_pos.mpr hε1)).ne'
          rw [ite_eq_left rfl, ite_eq_left rfl, ENNReal.div_eq_inv_mul,
            ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top k)))
              (Or.inr h1ε_ne),
            inv_inv, mul_comm (k : ℝ≥0∞), mul_comm _ (ENNReal.ofReal (1 - ε)), ← mul_assoc,
            ← mul_assoc, ENNReal.mul_inv_cancel h1ε_ne ENNReal.ofReal_ne_top, one_mul,
            ENNReal.toReal_natCast, mul_assoc, ← ENNReal.ofReal_natCast k,
            ← ENNReal.ofReal_inv_of_pos hk_pos,
            ← ENNReal.ofReal_mul (inv_nonneg.mpr hk_pos.le),
            ← ENNReal.ofReal_mul (klFun_nonneg hk_pos.le)]
        · rw [ite_eq_right hix, ite_eq_right hix]
          simp [klFun_zero, ← hmarg_cast i, hmarg_i]
      have hlast_term :
          ENNReal.ofReal (klFun ((κ x {Fin.last k} / (κ ∘ₘ unif) {Fin.last k}).toReal)) *
            (κ ∘ₘ unif) {Fin.last k} = 0 := by
        rw [kAryErasureChannel_apply_singleton, hmarg_last]
        dsimp only [kAryErasureProb]
        rw [ite_eq_right (Ne.symm (Fin.castSucc_ne_last x)), ite_eq_left rfl,
          ENNReal.div_self (ENNReal.ofReal_pos.mpr hε_pos).ne' ENNReal.ofReal_ne_top]
        simp [klFun_one]
      rw [Finset.sum_congr rfl fun i _ ↦ hcast_term i, hlast_term, add_zero]
      have h_nonneg : ∀ i : Fin k,
          0 ≤ (if i = x then klFun (k : ℝ) else 1) * ((k : ℝ)⁻¹ * (1 - ε)) := fun i ↦ by
        have h1ε_nonneg : 0 ≤ 1 - ε := sub_nonneg.mpr hε1.le
        split_ifs
        · exact mul_nonneg (klFun_nonneg hk_pos.le)
            (mul_nonneg (inv_nonneg.mpr hk_pos.le) h1ε_nonneg)
        · exact mul_nonneg zero_le_one (mul_nonneg (inv_nonneg.mpr hk_pos.le) h1ε_nonneg)
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ h_nonneg i), ← Finset.sum_mul,
        sum_ite_eq_const, Fintype.card_fin, klFun_apply]
      congr 1
      dsimp only [c_real]
      field_simp [hk_pos.ne']
      ring
  have htopsoe := (achieves_capacity_iff_klDiv_le_and_ae_eq (κ := κ) (μ_star := unif)
    (c := c) ENNReal.ofReal_ne_top).2
    ⟨fun x ↦ le_of_eq (hkl_const x), Eventually.of_forall hkl_const⟩
  exact isCapacityAchieving_iff_forall_le.2
    ⟨inferInstance, fun ν hν ↦ (htopsoe.2 ν hν).trans_eq htopsoe.1.symm⟩

/-- **Compound symmetry of $\boldsymbol{K}$ for the $k$-ary erasure channel**: the channel
information matrix at the uniform input distribution has diagonal entries $k(1 - \varepsilon) +
\varepsilon$ and off-diagonal entries $\varepsilon$. -/
theorem hasEqualDiagAndOffDiag_channelInfoMatrix_kAryErasureChannel (k : ℕ) [NeZero k] {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    HasEqualDiagAndOffDiag (channelInfoMatrix (kAryErasureChannel k ε)
      (ProbabilityTheory.uniformOn (Set.univ : Set (Fin k)))) := by
  let κ := kAryErasureChannel k ε
  let unif := ProbabilityTheory.uniformOn (Set.univ : Set (Fin k))
  have : IsMarkovKernel κ := isMarkovKernel_kAryErasureChannel k hε0 hε1.le
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  have hunif_x : ∀ x : Fin k, unif {x} = (k : ℝ≥0∞)⁻¹ := fun x ↦ by
    simp [unif, ProbabilityTheory.uniformOn_univ]
  have hmarg_cast : ∀ x₀ : Fin k,
      (κ ∘ₘ unif).real {x₀.castSucc} = (k : ℝ)⁻¹ * (1 - ε) := fun x₀ ↦ by
    rw [Measure.real, Measure.bind_apply (measurableSet_singleton x₀.castSucc)
      (Kernel.aemeasurable _), lintegral_fintype]
    have hterm : ∀ x : Fin k, κ x {x₀.castSucc} * unif {x} =
        if x = x₀ then (k : ℝ≥0∞)⁻¹ * ENNReal.ofReal (1 - ε) else 0 := fun x ↦ by
      rw [mul_comm, hunif_x, kAryErasureChannel_apply_singleton]
      dsimp only [kAryErasureProb]
      simp only [Fin.castSucc_inj, Fin.castSucc_ne_last, ↓reduceIte]
      by_cases hx : x = x₀
      · subst hx; simp
      · simp [hx, Ne.symm hx]
    rw [Finset.sum_congr rfl fun x _ ↦ hterm x,
      Finset.sum_ite_eq' Finset.univ x₀ (fun _ ↦ (k : ℝ≥0∞)⁻¹ * ENNReal.ofReal (1 - ε)),
      ite_eq_left (Finset.mem_univ x₀),
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hε1.le)]
  have hmarg_last : (κ ∘ₘ unif).real {Fin.last k} = ε := by
    rw [Measure.real, Measure.bind_apply (measurableSet_singleton (Fin.last k))
      (Kernel.aemeasurable _), lintegral_fintype]
    have hterm : ∀ x : Fin k, κ x {Fin.last k} * unif {x} =
        (k : ℝ≥0∞)⁻¹ * ENNReal.ofReal ε := fun x ↦ by
      rw [mul_comm, hunif_x, kAryErasureChannel_apply_singleton]
      dsimp only [kAryErasureProb]
      rw [ite_eq_right (Ne.symm (Fin.castSucc_ne_last x)), ite_eq_left rfl]
    rw [Finset.sum_congr rfl fun x _ ↦ hterm x,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne k))
        (ENNReal.natCast_ne_top k), one_mul, ENNReal.toReal_ofReal hε0]
  have hentry : ∀ i j : Fin k, channelInfoMatrix κ unif i j =
      (if i = j then (k : ℝ) * (1 - ε) else 0) + ε := fun i j ↦ by
    rw [channelInfoMatrix_apply, Fin.sum_univ_castSucc]
    rw [Finset.sum_congr rfl fun x₀ _ ↦ by
      rw [kAryErasureChannel_real_singleton k hε0 hε1.le,
        kAryErasureChannel_real_singleton k hε0 hε1.le, hmarg_cast x₀],
      kAryErasureChannel_real_singleton k hε0 hε1.le,
      kAryErasureChannel_real_singleton k hε0 hε1.le, hmarg_last]
    have hcast : ∀ x₀ : Fin k,
        kAryErasureProb k ε i x₀.castSucc * kAryErasureProb k ε j x₀.castSucc /
          ((k : ℝ)⁻¹ * (1 - ε)) =
        if i = j ∧ x₀ = i then (k : ℝ) * (1 - ε) else 0 := fun x₀ ↦ by
      dsimp only [kAryErasureProb]
      simp only [Fin.castSucc_inj, Fin.castSucc_ne_last, ↓reduceIte]
      by_cases hxi : x₀ = i
      · by_cases hij : i = j
        · rw [ite_eq_left hxi, ite_eq_left (hxi.trans hij), ite_eq_left ⟨hij, hxi⟩]
          have h1ε : 1 - ε ≠ 0 := sub_ne_zero.mpr (ne_of_gt hε1)
          field_simp [hk_pos.ne', h1ε]
        · have hxj : x₀ ≠ j := fun h ↦ hij (hxi.symm.trans h)
          rw [ite_eq_left hxi, ite_eq_right hxj, ite_eq_right (fun h ↦ hij h.1),
            mul_zero, zero_div]
      · rw [ite_eq_right hxi, zero_mul, zero_div, ite_eq_right (fun h ↦ hxi h.2)]
    have hlast : kAryErasureProb k ε i (Fin.last k) * kAryErasureProb k ε j (Fin.last k) / ε =
        ε := by
      dsimp only [kAryErasureProb]
      simp only [Ne.symm (Fin.castSucc_ne_last _), ↓reduceIte]
      rcases eq_or_ne ε 0 with rfl | hε_ne
      · simp
      · exact mul_div_cancel_right₀ ε hε_ne
    simp_rw [hcast, hlast]
    by_cases hij : i = j
    · subst hij
      simp [Finset.sum_ite_eq' Finset.univ i]
    · simp [hij]
  rw [hasEqualDiagAndOffDiag_iff]
  refine ⟨fun i j ↦ ?_, fun i₁ j₁ i₂ j₂ h1 h2 ↦ ?_⟩
  · rw [hentry i i, hentry j j]
    simp only [↓reduceIte]
  · rw [hentry i₁ j₁, hentry i₂ j₂, ite_eq_right h1, ite_eq_right h2]

/-- **Section 4 verification for the $k$-ary erasure channel (`arXiv:2606.09698v1`, line 490)**:
every $k$-ary erasure channel with $k \ge 1$ and $\varepsilon \in [0, 1)$ satisfies all three
conditions of Theorem 3. -/
theorem satisfiesTheorem3Conditions_kAryErasureChannel (k : ℕ) [NeZero k] {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    SatisfiesTheorem3Conditions (kAryErasureChannel k ε) := by
  rw [satisfiesTheorem3Conditions_iff]
  exact ⟨isInputIdentifiableChannel_kAryErasureChannel k hε0 hε1,
    isCapacityAchieving_kAryErasureChannel_uniformOn k hε0 hε1,
    hasEqualDiagAndOffDiag_channelInfoMatrix_kAryErasureChannel k hε0 hε1⟩

/-- **Theorem 3 sufficiency for the $k$-ary erasure channel**: any permuted posterior matching
encoder is information-maximizing and step-$t$ MMSE-optimal. -/
theorem permutedPosteriorMatching_isInfoMaxMMSEOptimal_kAryErasure (k n : ℕ) [NeZero k] {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (μW : Measure ℝ) [IsProbabilityMeasure μW] [NullSingletonClass μW] (hw2 : MemLp id 2 μW)
    (σ : (t : Fin n) → (Fin t.1 → Fin (k + 1)) → Equiv.Perm (Fin k)) (t : Fin n) :
    IsInfoMaxMMSEOptimal μW (kAryErasureChannel k ε) id
      (permutedPosteriorMatchingEncoder μW (kAryErasureChannel k ε) σ)
      (measurable_permutedPosteriorMatchingEncoder μW (kAryErasureChannel k ε) σ) t := by
  have : IsMarkovKernel (kAryErasureChannel k ε) :=
    isMarkovKernel_kAryErasureChannel k hε0 hε1.le
  exact permutedPosteriorMatching_isInfoMaxMMSEOptimal μW hw2 (kAryErasureChannel k ε)
    (satisfiesTheorem3Conditions_kAryErasureChannel k hε0 hε1) σ t

/-- **Theorem 3 canonical posterior matching optimality for the $k$-ary erasure channel**. -/
theorem posteriorMatching_isInfoMaxMMSEOptimal_kAryErasure (k n : ℕ) [NeZero k] {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (μW : Measure ℝ) [IsProbabilityMeasure μW] [NullSingletonClass μW] (hw2 : MemLp id 2 μW)
    (t : Fin n) :
    IsInfoMaxMMSEOptimal μW (kAryErasureChannel k ε) id
      (posteriorMatchingEncoder μW (kAryErasureChannel k ε))
      (measurable_posteriorMatchingEncoder μW (kAryErasureChannel k ε)) t := by
  have : IsMarkovKernel (kAryErasureChannel k ε) :=
    isMarkovKernel_kAryErasureChannel k hε0 hε1.le
  exact posteriorMatching_isInfoMaxMMSEOptimal μW hw2 (kAryErasureChannel k ε)
    (satisfiesTheorem3Conditions_kAryErasureChannel k hε0 hε1) t

/-- **Theorem 3 essential uniqueness for the $k$-ary erasure channel**: every optimal encoder
sequence agrees almost surely at step $t$ with a history-permuted posterior matching step. -/
theorem ae_eq_permutedPosteriorMatchingStep_of_isInfoMaxMMSEOptimal_kAryErasure (k n : ℕ)
    [NeZero k] {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (μW : Measure ℝ) [IsProbabilityMeasure μW] [NullSingletonClass μW] (hw2 : MemLp id 2 μW)
    (φ : EncoderSeq ℝ (Fin k) (Fin (k + 1)) n) (hφ : IsMeasurableEncoderSeq φ) (t : Fin n)
    (hopt : IsInfoMaxMMSEOptimal μW (kAryErasureChannel k ε) id φ hφ t) :
    ∃ σ_y : (Fin t.1 → Fin (k + 1)) → Equiv.Perm (Fin k),
      ∀ᵐ ω ∂feedbackMeasure μW (kAryErasureChannel k ε) φ hφ,
        ω.2.1 t = permutedPosteriorMatchingStep (σ_y (outputPrefix (fun i ω' ↦ ω'.2.2 i) t ω))
          (conditionalPosteriorLaw μW (kAryErasureChannel k ε) t.1
            (prefixEncoder φ t.1 t.2.le) (outputPrefix (fun i ω' ↦ ω'.2.2 i) t ω)) ω.1 := by
  have : IsMarkovKernel (kAryErasureChannel k ε) :=
    isMarkovKernel_kAryErasureChannel k hε0 hε1.le
  exact ae_eq_permutedPosteriorMatchingStep_of_isInfoMaxMMSEOptimal μW hw2
    (kAryErasureChannel k ε)
    (satisfiesTheorem3Conditions_kAryErasureChannel k hε0 hε1) φ hφ t hopt

end KAryErasureChannel

section SeparationAndNonVacuity

private lemma isProbabilityMeasure_volume_Icc_zero_one :
    IsProbabilityMeasure ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply' measurableSet_Icc, Set.univ_inter, Real.volume_Icc]
  norm_num

private lemma nullSingletonClass_volume_Icc_zero_one :
    NullSingletonClass ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) := by
  refine ⟨fun w ↦ ?_⟩
  rw [Measure.restrict_apply' measurableSet_Icc]
  exact measure_mono_null Set.inter_subset_left (measure_singleton w)

private lemma memLp_id_volume_Icc_zero_one :
    MemLp (id : ℝ → ℝ) 2 ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) := by
  have := isProbabilityMeasure_volume_Icc_zero_one
  refine memLp_of_bounded (a := 0) (b := 1) ?_ aestronglyMeasurable_id 2
  rw [ae_restrict_iff' measurableSet_Icc]
  exact Eventually.of_forall fun _ hw ↦ hw

/-- **Separation between information maximization and MMSE optimality (`arXiv:2606.09698v1`,
Section 1, line 120)**: even over a noiseless binary channel (`k = l = 2`, `n = 1`) with continuous
uniform source $W \sim \mathrm{Unif}([0, 1])$, posterior matching is sufficient for achieving
maximal mutual information $I(W; Y^n) = n C(\kappa)$ but is *not* necessary: the symmetric-band
encoder $\varphi_{\mathrm{alt}}(w) = \mathbf{1}_{w \in [1/4, 3/4]}$ belongs to $\mathsf{\Phi}$ yet
fails to minimize step-1 MMSE. -/
theorem exists_infoMaxEncoder_not_mmseOptimal :
    ∃ (μW : Measure ℝ) (_ : IsProbabilityMeasure μW) (_ : NullSingletonClass μW)
      (_ : MemLp id 2 μW) (κ : Kernel (Fin 2) (Fin 2)) (_ : IsMarkovKernel κ)
      (φ : EncoderSeq ℝ (Fin 2) (Fin 2) 1) (hφ : IsMeasurableEncoderSeq φ),
      φ ∈ infoMaxEncoders μW κ 1 ∧ ¬ IsInfoMaxMMSEOptimal μW κ id φ hφ 0 := by
  classical
  let μW : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
  have : IsProbabilityMeasure μW := isProbabilityMeasure_volume_Icc_zero_one
  have : NullSingletonClass μW := nullSingletonClass_volume_Icc_zero_one
  have hw2 : MemLp id 2 μW := memLp_id_volume_Icc_zero_one
  let κ : Kernel (Fin 2) (Fin 2) := kArySymmetricChannel 2 0
  have : IsMarkovKernel κ := isMarkovKernel_kArySymmetricChannel 2 le_rfl zero_le_one
  have hT3 : SatisfiesTheorem3Conditions κ :=
    satisfiesTheorem3Conditions_kArySymmetricChannel (k := 2) (ε := 0) le_rfl le_rfl
      zero_le_one (by norm_num)
  have hcap_unif : IsCapacityAchieving κ (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 2))) :=
    (satisfiesTheorem3Conditions_iff.1 hT3).2.1
  have hId : IsInputIdentifiableChannel κ := (satisfiesTheorem3Conditions_iff.1 hT3).1
  let ψ_alt : ℝ → Fin 2 := fun w ↦ if w ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) then 1 else 0
  have hψ_alt_m : Measurable ψ_alt :=
    Measurable.ite measurableSet_Icc measurable_const measurable_const
  let φ_alt : EncoderSeq ℝ (Fin 2) (Fin 2) 1 := fun _ p ↦ ψ_alt p.1
  have hφ_alt : IsMeasurableEncoderSeq φ_alt := isMeasurableEncoderSeq_iff.2 fun _ ↦
    hψ_alt_m.comp measurable_fst
  have hX_meas : ∀ s : Fin 1,
      Measurable (fun ω : ℝ × (Fin 1 → Fin 2) × (Fin 1 → Fin 2) ↦ ω.2.1 s) := fun s ↦
    (measurable_pi_apply s).comp (measurable_fst.comp measurable_snd)
  have hY_meas : ∀ s : Fin 1,
      Measurable (fun ω : ℝ × (Fin 1 → Fin 2) × (Fin 1 → Fin 2) ↦ ω.2.2 s) := fun s ↦
    (measurable_pi_apply s).comp (measurable_snd.comp measurable_snd)
  have hpref0_eq : outputPrefix (fun (i : Fin 1)
      (ω : ℝ × (Fin 1 → Fin 2) × (Fin 1 → Fin 2)) ↦ ω.2.2 i) 0 =
      fun _ ↦ (Fin.elim0 : Fin (0 : Fin 1).1 → Fin 2) := by
    ext ω i; exact Fin.elim0 i
  let unif : Measure (Fin 2) := ProbabilityTheory.uniformOn (Set.univ : Set (Fin 2))
  let P_alt := feedbackMeasure μW κ φ_alt hφ_alt
  have hX0_law : P_alt.map (fun ω ↦ ω.2.1 0) = unif := by
    have hdet := isDeterministicFeedbackProcess_iff.1
      (isDeterministicFeedbackProcess_feedbackMeasure μW κ φ_alt hφ_alt)
    have hX0_ae : (fun ω ↦ ω.2.1 0) =ᵐ[P_alt] ψ_alt ∘ Prod.fst := by
      filter_upwards [hdet.2.2 0] with ω hω
      rw [hω]; rfl
    rw [Measure.map_congr hX0_ae, ← Measure.map_map hψ_alt_m measurable_fst,
      feedbackMeasure_map_source]
    ext s _
    have hs_eq : s = ⋃ i ∈ s.toFinset, ({i} : Set (Fin 2)) := by ext i; simp
    have hdisj : Set.PairwiseDisjoint (↑s.toFinset : Set (Fin 2))
        (fun i : Fin 2 ↦ ({i} : Set (Fin 2))) :=
      fun _ _ _ _ hne ↦ Set.disjoint_singleton.2 hne
    conv_lhs => rw [hs_eq]
    conv_rhs => rw [hs_eq]
    rw [measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_singleton _),
      measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_singleton _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Measure.map_apply hψ_alt_m (measurableSet_singleton i)]
    have hhalf : ENNReal.ofReal (3 / 4 - 1 / 4) = (2 : ℝ≥0∞)⁻¹ := by
      rw [show (3 / 4 - 1 / 4 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
        ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
    · have hpre0 : ψ_alt ⁻¹' {0} = (Set.Icc (1 / 4 : ℝ) (3 / 4))ᶜ := by
        ext w; simp [ψ_alt]
      rw [hpre0, prob_compl_eq_one_sub measurableSet_Icc,
        Measure.restrict_apply' measurableSet_Icc, Set.inter_eq_left.mpr
          (Set.Icc_subset_Icc (by norm_num) (by norm_num)),
        Real.volume_Icc, hhalf]
      simp only [unif, ProbabilityTheory.uniformOn_univ, Measure.count_singleton,
        Fintype.card_fin, Nat.cast_ofNat, one_div]
      exact ENNReal.sub_eq_of_eq_add (by simp)
        (by rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)])
    · have hpre1 : ψ_alt ⁻¹' {1} = Set.Icc (1 / 4 : ℝ) (3 / 4) := by
        ext w; simp [ψ_alt]
      rw [hpre1, Measure.restrict_apply' measurableSet_Icc,
        Set.inter_eq_left.mpr (Set.Icc_subset_Icc (by norm_num) (by norm_num)),
        Real.volume_Icc, hhalf]
      simp [unif, ProbabilityTheory.uniformOn_univ]
  have hmem_alt : φ_alt ∈ infoMaxEncoders μW κ 1 := by
    refine mem_infoMaxEncoders_of_sufficient μW κ φ_alt hφ_alt (fun t ↦ ?_) (fun t ↦ ?_)
    · fin_cases t; simp only [Fin.zero_eta]; rw [hX0_law]; exact hcap_unif
    · fin_cases t; simp only [Fin.zero_eta]; rw [hpref0_eq]; exact indepFun_const_right _ _
  refine ⟨μW, inferInstance, inferInstance, hw2, κ, inferInstance, φ_alt, hφ_alt, hmem_alt, ?_⟩
  intro hopt
  have hmin := (isInfoMaxMMSEOptimal_iff μW κ id φ_alt hφ_alt 0).1 hopt
  let φ_pm := posteriorMatchingEncoder (n := 1) μW κ
  have hφ_pm : IsMeasurableEncoderSeq φ_pm := measurable_posteriorMatchingEncoder μW κ
  have hmem_pm : φ_pm ∈ infoMaxEncoders μW κ 1 :=
    posteriorMatching_mem_infoMaxEncoders μW κ hcap_unif
  have hmmse_le : mmsePrefix (feedbackMeasure μW κ φ_alt hφ_alt) (id ∘ Prod.fst)
      (fun i ω ↦ ω.2.2 i) 0 ≤
      mmsePrefix (feedbackMeasure μW κ φ_pm hφ_pm) (id ∘ Prod.fst)
        (fun i ω ↦ ω.2.2 i) 0 :=
    hmin.2 φ_pm hφ_pm hmem_pm (fun s hs ↦ absurd hs (Fin.not_lt_zero s))
  let P_pm := feedbackMeasure μW κ φ_pm hφ_pm
  have hW_alt : MemLp (id ∘ Prod.fst : ℝ × (Fin 1 → Fin 2) × (Fin 1 → Fin 2) → ℝ) 2 P_alt :=
    memLp_fst_feedbackMeasure μW κ φ_alt hφ_alt hw2
  have hW_pm : MemLp (id ∘ Prod.fst : ℝ × (Fin 1 → Fin 2) × (Fin 1 → Fin 2) → ℝ) 2 P_pm :=
    memLp_fst_feedbackMeasure μW κ φ_pm hφ_pm hw2
  have hW_sq_aes : AEStronglyMeasurable (fun w : ℝ ↦ id w ^ 2) μW :=
    hw2.aestronglyMeasurable.pow 2
  have hW_eq : ∫ ω, (id ∘ Prod.fst) ω ^ 2 ∂P_alt = ∫ ω, (id ∘ Prod.fst) ω ^ 2 ∂P_pm := by
    rw [integral_sq_fst_feedbackMeasure μW κ φ_alt hφ_alt hW_sq_aes,
      integral_sq_fst_feedbackMeasure μW κ φ_pm hφ_pm hW_sq_aes]
  let Z0 : ℝ × (Fin 1 → Fin 2) × (Fin 1 → Fin 2) → Fin 1 → Fin 2 :=
    prefixTake 1 le_rfl ∘ outputTuple (fun i ω ↦ ω.2.2 i)
  have hZ0 : Measurable Z0 :=
    (measurable_prefixTake 1 le_rfl).comp (measurable_outputTuple hY_meas)
  change mmse P_alt (id ∘ Prod.fst) Z0 ≤ mmse P_pm (id ∘ Prod.fst) Z0 at hmmse_le
  rw [mmse_le_iff_integral_condExp_sq_ge hW_alt hW_pm hW_eq hZ0 hZ0] at hmmse_le
  have hpref0_pre : outputPrefix (fun (i : Fin 1) (ω : ℝ × (Fin 1 → Fin 2) × (Fin 1 → Fin 2)) ↦
      ω.2.2 i) 0 ⁻¹' {(Fin.elim0 : Fin 0 → Fin 2)} = Set.univ := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    ext i; exact Fin.elim0 i
  have hquad_alt : ∫ ω, P_alt[(id ∘ Prod.fst) | MeasurableSpace.comap Z0 inferInstance] ω ^ 2
      ∂P_alt =
      dotProduct (condPosteriorMeanVec P_alt Prod.fst (fun i ω ↦ ω.2.2 i)
          (fun i ω ↦ ω.2.1 i) unif 0 Fin.elim0)
        ((channelInfoMatrix κ unif).mulVec (condPosteriorMeanVec P_alt Prod.fst
          (fun i ω ↦ ω.2.2 i) (fun i ω ↦ ω.2.1 i) unif 0 Fin.elim0)) := by
    have hdet := isDeterministicFeedbackProcess_iff.1
      (isDeterministicFeedbackProcess_feedbackMeasure μW κ φ_alt hφ_alt)
    have hmax_alt : mutualInfoRV (id ∘ Prod.fst) (outputTuple fun t ω ↦ ω.2.2 t) P_alt =
        ((1 : ℕ) : ℝ≥0∞) * channelCapacity κ :=
      hdet.1.mutualInfoRV_eq_mul_channelCapacity_of_sufficient ⟨φ_alt, hφ_alt, hdet.2.2⟩
        (fun t ↦ by fin_cases t; simp only [Fin.zero_eta]; rw [hX0_law]; exact hcap_unif)
        (fun t ↦ by
          fin_cases t; simp only [Fin.zero_eta]; rw [hpref0_eq]; exact indepFun_const_right _ _)
    have hsum := integral_condExp_sq_prefix_eq_sum_fiberMean hW_alt hX_meas hY_meas
      hdet.1 hId hmax_alt hcap_unif 0
    have h1 : P_alt (outputPrefix (fun i ω ↦ ω.2.2 i) 0 ⁻¹'
        ({Fin.elim0} : Set (Fin (0 : Fin 1).1 → Fin 2))) = 1 := by
      rw [hpref0_pre, measure_univ]
    have h2 : P_alt.real (outputPrefix (fun i ω ↦ ω.2.2 i) 0 ⁻¹'
        ({Fin.elim0} : Set (Fin (0 : Fin 1).1 → Fin 2))) = 1 := by
      rw [measureReal_def, h1, ENNReal.toReal_one]
    have h3 : P_alt (outputPrefix (fun i ω ↦ ω.2.2 i) 0 ⁻¹'
        ({Fin.elim0} : Set (Fin (0 : Fin 1).1 → Fin 2))) ≠ 0 := by
      rw [h1]; exact one_ne_zero
    change ∫ ω, P_alt[(id ∘ Prod.fst) | MeasurableSpace.comap
      (prefixTake ((0 : Fin 1).1 + 1) (Nat.succ_le_of_lt (0 : Fin 1).2) ∘
        outputTuple (fun t ω ↦ ω.2.2 t)) inferInstance] ω ^ 2 ∂P_alt = _
    rw [hsum]
    refine (Finset.sum_eq_single (Fin.elim0 : Fin (0 : Fin 1).1 → Fin 2)
      (fun y _ hy ↦ absurd (Subsingleton.elim y _) hy)
      (fun hy ↦ absurd (Finset.mem_univ _) hy)).trans ?_
    have h_id_eq : (id ∘ Prod.fst : ℝ × (Fin 1 → Fin 2) × (Fin 1 → Fin 2) → ℝ) = Prod.fst := rfl
    have hW_alt_int : Integrable (id ∘ Prod.fst) P_alt := hW_alt.integrable (by norm_num)
    rw [h2, one_mul, h_id_eq]
    exact condStepExpectedSq_eq_quadForm measurable_fst hW_alt_int hX_meas hY_meas
      hdet.1 hX0_law (by rw [hpref0_eq]; exact indepFun_const_right _ _) h3
  have hpost0 : conditionalPosteriorLaw μW κ (0 : Fin 1).1
      (prefixEncoder (permutedPosteriorMatchingEncoder μW κ
        (fun _ _ ↦ Equiv.refl (Fin 2))) (0 : Fin 1).1 (0 : Fin 1).2.le)
      (Fin.elim0 : Fin (0 : Fin 1).1 → Fin 2) = μW := by
    rw [conditionalPosteriorLaw_eq_cond_map_prefix μW κ
      (permutedPosteriorMatchingEncoder μW κ (fun _ _ ↦ Equiv.refl (Fin 2)))
      (measurable_permutedPosteriorMatchingEncoder _ _ _) (0 : Fin 1) _
      (by rw [hpref0_pre, measure_univ]; exact one_ne_zero),
      hpref0_pre]
    simp [ProbabilityTheory.cond, feedbackMeasure_map_source]
  have hpm0_eq : ∀ w : ℝ, φ_pm 0 (w, Fin.elim0) = posteriorMatchingStep μW w := fun w ↦ by
    change permutedPosteriorMatchingEncoder (n := 1) μW κ
      (fun _ _ ↦ Equiv.refl (Fin 2)) 0 (w, Fin.elim0) = posteriorMatchingStep μW w
    rw [permutedPosteriorMatchingEncoder_apply, hpost0]
    rfl
  have hquad_pm : ∫ ω, P_pm[(id ∘ Prod.fst) | MeasurableSpace.comap Z0 inferInstance] ω ^ 2
      ∂P_pm =
      dotProduct (condPosteriorMeanVec P_pm Prod.fst (fun i ω ↦ ω.2.2 i)
          (fun i ω ↦ ω.2.1 i) unif 0 Fin.elim0)
        ((channelInfoMatrix κ unif).mulVec (condPosteriorMeanVec P_pm Prod.fst
          (fun i ω ↦ ω.2.2 i) (fun i ω ↦ ω.2.1 i) unif 0 Fin.elim0)) := by
    have hdet := isDeterministicFeedbackProcess_iff.1
      (isDeterministicFeedbackProcess_feedbackMeasure μW κ φ_pm hφ_pm)
    have hpm_law : P_pm.map (fun ω ↦ ω.2.1 0) = unif := by
      have h0_ae : (fun ω : ℝ × (Fin 1 → Fin 2) × (Fin 1 → Fin 2) ↦ ω.2.1 0) =ᵐ[P_pm]
          (fun w ↦ permutedPosteriorMatchingStep (Equiv.refl (Fin 2)) μW w) ∘ Prod.fst := by
        filter_upwards [hdet.2.2 0] with ω hω
        rw [hω]
        have hy0 : outputPrefix (fun i ω' ↦ ω'.2.2 i) (0 : Fin 1) ω = Fin.elim0 := by
          ext i; exact Fin.elim0 i
        rw [hy0, hpm0_eq]
        rfl
      rw [Measure.map_congr h0_ae,
        ← Measure.map_map (measurable_permutedPosteriorMatchingStep _ _) measurable_fst,
        feedbackMeasure_map_source]
      exact map_permutedPosteriorMatchingStep_of_noAtoms (Equiv.refl (Fin 2)) μW
    have hmax_pm : mutualInfoRV (id ∘ Prod.fst) (outputTuple fun t ω ↦ ω.2.2 t) P_pm =
        ((1 : ℕ) : ℝ≥0∞) * channelCapacity κ :=
      hdet.1.mutualInfoRV_eq_mul_channelCapacity_of_sufficient ⟨φ_pm, hφ_pm, hdet.2.2⟩
        (fun t ↦ by
          fin_cases t
          change IsCapacityAchieving κ (P_pm.map fun ω ↦ ω.2.1 0)
          rw [hpm_law]
          exact hcap_unif)
        (fun t ↦ by
          fin_cases t
          change (fun ω ↦ ω.2.1 0) ⟂ᵢ[P_pm] outputPrefix (fun i ω ↦ ω.2.2 i) 0
          rw [hpref0_eq]
          exact indepFun_const_right _ _)
    have hsum := integral_condExp_sq_prefix_eq_sum_fiberMean hW_pm hX_meas hY_meas
      hdet.1 hId hmax_pm hcap_unif 0
    have h1 : P_pm (outputPrefix (fun i ω ↦ ω.2.2 i) 0 ⁻¹'
        ({Fin.elim0} : Set (Fin (0 : Fin 1).1 → Fin 2))) = 1 := by
      rw [hpref0_pre, measure_univ]
    have h2 : P_pm.real (outputPrefix (fun i ω ↦ ω.2.2 i) 0 ⁻¹'
        ({Fin.elim0} : Set (Fin (0 : Fin 1).1 → Fin 2))) = 1 := by
      rw [measureReal_def, h1, ENNReal.toReal_one]
    have h3 : P_pm (outputPrefix (fun i ω ↦ ω.2.2 i) 0 ⁻¹'
        ({Fin.elim0} : Set (Fin (0 : Fin 1).1 → Fin 2))) ≠ 0 := by
      rw [h1]; exact one_ne_zero
    change ∫ ω, P_pm[(id ∘ Prod.fst) | MeasurableSpace.comap
      (prefixTake ((0 : Fin 1).1 + 1) (Nat.succ_le_of_lt (0 : Fin 1).2) ∘
        outputTuple (fun t ω ↦ ω.2.2 t)) inferInstance] ω ^ 2 ∂P_pm = _
    rw [hsum]
    refine (Finset.sum_eq_single (Fin.elim0 : Fin (0 : Fin 1).1 → Fin 2)
      (fun y _ hy ↦ absurd (Subsingleton.elim y _) hy)
      (fun hy ↦ absurd (Finset.mem_univ _) hy)).trans ?_
    have h_id_eq : (id ∘ Prod.fst : ℝ × (Fin 1 → Fin 2) × (Fin 1 → Fin 2) → ℝ) = Prod.fst := rfl
    have hW_pm_int : Integrable (id ∘ Prod.fst) P_pm := hW_pm.integrable (by norm_num)
    rw [h2, one_mul, h_id_eq]
    exact condStepExpectedSq_eq_quadForm measurable_fst hW_pm_int hX_meas hY_meas
      hdet.1 hpm_law (by rw [hpref0_eq]; exact indepFun_const_right _ _) h3
  rw [hquad_alt, hquad_pm] at hmmse_le
  have hK_entry : ∀ i j : Fin 2, channelInfoMatrix κ unif i j = if i = j then 2 else 0 := by
    intro i j
    rw [channelInfoMatrix_apply]
    dsimp only [κ]
    have hmarg : ∀ y : Fin 2, (kArySymmetricChannel 2 0 ∘ₘ unif).real {y} = 2⁻¹ := fun y ↦ by
      rw [kArySymmetricChannel_compProd_uniformOn 2 le_rfl zero_le_one]
      simp [measureReal_def, ProbabilityTheory.uniformOn_univ]
    simp_rw [hmarg, kArySymmetricChannel_real_singleton 2 le_rfl zero_le_one]
    fin_cases i <;> fin_cases j <;> norm_num [kArySymmetricProb, Fin.sum_univ_two]
  have hquad_simpl : ∀ b : Fin 2 → ℝ,
      dotProduct b ((channelInfoMatrix κ unif).mulVec b) = 2 * (b 0 ^ 2 + b 1 ^ 2) := fun b ↦ by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, hK_entry]
    norm_num
    ring
  rw [hquad_simpl, hquad_simpl] at hmmse_le
  have hb_formula : ∀ (φ : EncoderSeq ℝ (Fin 2) (Fin 2) 1) (hφ : IsMeasurableEncoderSeq φ)
      (ψ : ℝ → Fin 2) (hψ_m : Measurable ψ) (hψ_law : μW.map ψ = unif)
      (hφ0 : ∀ w, φ 0 (w, Fin.elim0) = ψ w) (i : Fin 2),
      condPosteriorMeanVec (feedbackMeasure μW κ φ hφ) Prod.fst (fun s ω ↦ ω.2.2 s)
        (fun s ω ↦ ω.2.1 s) unif 0 Fin.elim0 i = ∫ w in ψ ⁻¹' {i}, w ∂μW := by
    intro φ hφ ψ hψ_m hψ_law hφ0 i
    let P := feedbackMeasure μW κ φ hφ
    have hdet := isDeterministicFeedbackProcess_iff.1
      (isDeterministicFeedbackProcess_feedbackMeasure μW κ φ hφ)
    have hX0_ae : (fun ω : ℝ × (Fin 1 → Fin 2) × (Fin 1 → Fin 2) ↦ ω.2.1 0) =ᵐ[P]
        ψ ∘ Prod.fst := by
      filter_upwards [hdet.2.2 0] with ω hω
      have hpre0 : outputPrefix (fun s (ω' : ℝ × (Fin 1 → Fin 2) × (Fin 1 → Fin 2)) ↦
          ω'.2.2 s) 0 ω = Fin.elim0 := by ext s; exact Fin.elim0 s
      rw [hω, hpre0, hφ0]
      rfl
    have hX0_law_i : P.real ((fun ω ↦ ω.2.1 0) ⁻¹' {i}) = unif.real {i} := by
      have hm : P.map (fun ω ↦ ω.2.1 0) = μW.map ψ := by
        rw [Measure.map_congr hX0_ae, ← Measure.map_map hψ_m measurable_fst,
          feedbackMeasure_map_source]
      rw [← hψ_law, ← hm]
      simp only [measureReal_def, ← Measure.map_apply (hX_meas 0) (measurableSet_singleton i)]
    rw [condPosteriorMeanVec_apply, hpref0_pre, Set.univ_inter, ← hX0_law_i,
      measureReal_mul_fiberMean Prod.fst (by
        rw [measureReal_def] at hX0_law_i
        intro h0
        rw [h0, ENNReal.toReal_zero] at hX0_law_i
        fin_cases i <;>
          norm_num [unif, measureReal_def, ProbabilityTheory.uniformOn_univ] at hX0_law_i)]
    have hset_ae : ((fun ω : ℝ × (Fin 1 → Fin 2) × (Fin 1 → Fin 2) ↦ ω.2.1 0) ⁻¹' {i}) =ᵐ[P]
        ((ψ ∘ Prod.fst) ⁻¹' {i}) := by
      have hnull : P {ω | ¬ ω.2.1 0 = (ψ ∘ Prod.fst) ω} = 0 := ae_iff.1 hX0_ae
      rw [ae_eq_set]
      refine ⟨measure_mono_null ?_ hnull, measure_mono_null ?_ hnull⟩
      · intro ω ⟨h1, h2⟩ hω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Function.comp_apply] at h1 h2 hω
        exact h2 (hω.symm.trans h1)
      · intro ω ⟨h1, h2⟩ hω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Function.comp_apply] at h1 h2 hω
        exact h2 (hω.trans h1)
    rw [setIntegral_congr_set hset_ae]
    change ∫ x in Prod.fst ⁻¹' (ψ ⁻¹' {i}), id x.1 ∂P = ∫ w in ψ ⁻¹' {i}, w ∂μW
    rw [← setIntegral_map (hψ_m (measurableSet_singleton i)) aestronglyMeasurable_id
        measurable_fst.aemeasurable,
      feedbackMeasure_map_source]
    rfl
  have hψ_alt_law : μW.map ψ_alt = unif := by
    have hdet := isDeterministicFeedbackProcess_iff.1
      (isDeterministicFeedbackProcess_feedbackMeasure μW κ φ_alt hφ_alt)
    have hX0_ae : (fun ω : ℝ × (Fin 1 → Fin 2) × (Fin 1 → Fin 2) ↦ ω.2.1 0) =ᵐ[P_alt]
        ψ_alt ∘ Prod.fst := by
      filter_upwards [hdet.2.2 0] with ω hω
      rw [hω]; rfl
    rw [← feedbackMeasure_map_source (μW := μW) (κ := κ) (φ := φ_alt) (hφ := hφ_alt),
      Measure.map_map hψ_alt_m measurable_fst, ← Measure.map_congr hX0_ae, hX0_law]
  have hint_id : Integrable id μW := hw2.integrable (by norm_num)
  have hint_Icc01 : IntegrableOn (fun w : ℝ ↦ w) (Set.Icc (0 : ℝ) 1) volume := hint_id
  let m0 : ℝ := ∫ w in Set.Ioo (0 : ℝ) (1 / 2), w
  have htrans : ∀ c : ℝ, ∫ w in Set.Ioo c (c + 1 / 2), w = m0 + c / 2 := fun c ↦ by
    have hpre : (fun w : ℝ ↦ w + c) ⁻¹' Set.Ioo c (c + 1 / 2) = Set.Ioo (0 : ℝ) (1 / 2) := by
      ext w; simp only [Set.mem_preimage, Set.mem_Ioo]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    calc ∫ w in Set.Ioo c (c + 1 / 2), w
        = ∫ w in Set.Ioo c (c + 1 / 2), w ∂(Measure.map (fun w : ℝ ↦ w + c) volume) := by
          rw [map_add_right_eq_self]
      _ = ∫ w in (fun w : ℝ ↦ w + c) ⁻¹' Set.Ioo c (c + 1 / 2), (w + c) :=
          setIntegral_map measurableSet_Ioo aestronglyMeasurable_id
            (measurable_add_const c).aemeasurable
      _ = ∫ w in Set.Ioo (0 : ℝ) (1 / 2), (w + c) := by rw [hpre]
      _ = (∫ w in Set.Ioo (0 : ℝ) (1 / 2), w) + ∫ _ in Set.Ioo (0 : ℝ) (1 / 2), c :=
          integral_add (hint_Icc01.mono_set (Set.Ioo_subset_Icc_self.trans
            (Set.Icc_subset_Icc le_rfl (by norm_num)))) (integrableOn_const (by simp))
      _ = m0 + c / 2 := by
          rw [setIntegral_const, Real.volume_real_Ioo_of_le (by norm_num)]
          dsimp only [m0]
          simp only [smul_eq_mul]
          ring
  have hμW_Ioo : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      ∫ w in Set.Ioo a b, w ∂μW = ∫ w in Set.Ioo a b, w := fun a b ha hab hb ↦ by
    dsimp only [μW]
    rw [Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_left.mpr (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc ha hb))]
  have hμW_Icc : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      ∫ w in Set.Icc a b, w ∂μW = ∫ w in Set.Ioo a b, w := fun a b ha hab hb ↦ by
    rw [setIntegral_congr_set Ioo_ae_eq_Icc.symm, hμW_Ioo a b ha hab hb]
  have hb_alt_1 : condPosteriorMeanVec P_alt Prod.fst (fun s ω ↦ ω.2.2 s)
      (fun s ω ↦ ω.2.1 s) unif 0 Fin.elim0 1 = m0 + 1 / 8 := by
    rw [hb_formula φ_alt hφ_alt ψ_alt hψ_alt_m hψ_alt_law (fun _ ↦ rfl) 1]
    have hpre1 : ψ_alt ⁻¹' {1} = Set.Icc (1 / 4 : ℝ) (3 / 4) := by
      ext w; simp [ψ_alt]
    rw [hpre1, hμW_Icc (1 / 4) (3 / 4) (by norm_num) (by norm_num) (by norm_num),
      show (3 / 4 : ℝ) = 1 / 4 + 1 / 2 by norm_num, htrans (1 / 4)]
    ring
  have hb_alt_0 : condPosteriorMeanVec P_alt Prod.fst (fun s ω ↦ ω.2.2 s)
      (fun s ω ↦ ω.2.1 s) unif 0 Fin.elim0 0 = m0 + 1 / 8 := by
    rw [hb_formula φ_alt hφ_alt ψ_alt hψ_alt_m hψ_alt_law (fun _ ↦ rfl) 0]
    have hpre0 : ψ_alt ⁻¹' {0} = (Set.Icc (1 / 4 : ℝ) (3 / 4))ᶜ := by
      ext w; simp [ψ_alt]
    rw [hpre0]
    have hsplit : (∫ w in Set.Icc (1 / 4 : ℝ) (3 / 4), w ∂μW) +
        ∫ w in (Set.Icc (1 / 4 : ℝ) (3 / 4))ᶜ, w ∂μW = ∫ w, w ∂μW :=
      integral_add_compl measurableSet_Icc hint_Icc01
    have htot : ∫ w, w ∂μW = 2 * m0 + 1 / 4 := by
      have huniv_eq : ∫ w, w ∂μW = ∫ w in Set.Ioo (0 : ℝ) 1, w := by
        change ∫ w in Set.Icc (0 : ℝ) 1, w = ∫ w in Set.Ioo (0 : ℝ) 1, w
        exact setIntegral_congr_set Ioo_ae_eq_Icc.symm
      rw [huniv_eq]
      have h12 : Set.Ioo (0 : ℝ) 1 =ᵐ[volume] Set.Ioo (0 : ℝ) (1 / 2) ∪ Set.Ioo (1 / 2 : ℝ) 1 := by
        rw [ae_eq_set]
        refine ⟨?_, ?_⟩
        · have hsub : Set.Ioo (0 : ℝ) 1 \ (Set.Ioo (0 : ℝ) (1 / 2) ∪ Set.Ioo (1 / 2 : ℝ) 1) ⊆
              {(1 / 2 : ℝ)} := by
            intro x ⟨⟨hx0, hx1⟩, hnot⟩
            simp only [Set.mem_union, Set.mem_Ioo, not_or, not_and_or, not_lt] at hnot
            have hge : 1 / 2 ≤ x := by rcases hnot.1 with h | h <;> linarith
            have hle : x ≤ 1 / 2 := by rcases hnot.2 with h | h <;> linarith
            exact Set.mem_singleton_iff.mpr (le_antisymm hle hge)
          exact measure_mono_null hsub (measure_singleton _)
        · rw [Set.sdiff_eq_empty.2 (Set.union_subset
            (Set.Ioo_subset_Ioo_right (by norm_num)) (Set.Ioo_subset_Ioo_left (by norm_num))),
            measure_empty]
      have hdisj12 : Disjoint (Set.Ioo (0 : ℝ) (1 / 2)) (Set.Ioo (1 / 2 : ℝ) 1) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1.2 h2.1
      have hsub1 : Set.Ioo (0 : ℝ) (1 / 2) ⊆ Set.Icc (0 : ℝ) 1 :=
        Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc le_rfl (by norm_num))
      have hsub2 : Set.Ioo (1 / 2 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) 1 :=
        Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc (by norm_num) le_rfl)
      have h_half_one : ∫ w in Set.Ioo (1 / 2 : ℝ) 1, w = m0 + 1 / 4 := by
        have h := htrans (1 / 2)
        norm_num at h
        exact h
      rw [setIntegral_congr_set h12,
        setIntegral_union hdisj12 measurableSet_Ioo (hint_Icc01.mono_set hsub1)
          (hint_Icc01.mono_set hsub2),
        h_half_one]
      dsimp only [m0]
      ring
    rw [hμW_Icc (1 / 4) (3 / 4) (by norm_num) (by norm_num) (by norm_num),
      show (3 / 4 : ℝ) = 1 / 4 + 1 / 2 by norm_num, htrans (1 / 4)] at hsplit
    linarith
  have hcdf_Ioo : ∀ w ∈ Set.Ioo (0 : ℝ) 1, cdf μW w = w := fun w ⟨hw0, hw1⟩ ↦ by
    rw [cdf_eq_real]
    dsimp only [μW]
    rw [measureReal_def, Measure.restrict_apply' measurableSet_Icc,
      show Set.Iic w ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 w by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
        exact ⟨fun ⟨hxw, hx0, _⟩ ↦ ⟨hx0, hxw⟩, fun ⟨hx0, hxw⟩ ↦ ⟨hxw, hx0, hxw.trans hw1.le⟩⟩,
      Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hw0.le]
  have hpm_step_0 : ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2), posteriorMatchingStep (k := 2) μW w = 0 := by
    intro w ⟨hw0, hw1⟩
    change permutedPosteriorMatchingStep (Equiv.refl (Fin 2)) μW w = 0
    rw [permutedPosteriorMatchingStep_eq_perm_discreteInvCDF_cdf,
      Equiv.refl_apply, hcdf_Ioo w ⟨hw0, by linarith⟩]
    exact discreteInvCDF_uniformOn_of_mem_Ioc (0 : Fin 2) ⟨by
      simp only [Fin.val_zero, CharP.cast_eq_zero, zero_div]; exact hw0, by
      simp only [Fin.val_zero, CharP.cast_eq_zero, zero_add, Nat.cast_ofNat]; linarith⟩
  have hpm_step_1 : ∀ w ∈ Set.Ioo (1 / 2 : ℝ) 1, posteriorMatchingStep (k := 2) μW w = 1 := by
    intro w ⟨hw0, hw1⟩
    change permutedPosteriorMatchingStep (Equiv.refl (Fin 2)) μW w = 1
    rw [permutedPosteriorMatchingStep_eq_perm_discreteInvCDF_cdf,
      Equiv.refl_apply, hcdf_Ioo w ⟨by linarith, hw1⟩]
    exact discreteInvCDF_uniformOn_of_mem_Ioc (1 : Fin 2) ⟨by
      simp only [Fin.val_one, Nat.cast_one]; linarith, by
      simp only [Fin.val_one, Nat.cast_one, one_add_one_eq_two, Nat.cast_ofNat,
        div_self (by norm_num : (2 : ℝ) ≠ 0)]
      exact hw1.le⟩
  have hb_pm_0 : condPosteriorMeanVec P_pm Prod.fst (fun s ω ↦ ω.2.2 s)
      (fun s ω ↦ ω.2.1 s) unif 0 Fin.elim0 0 = m0 := by
    rw [hb_formula φ_pm hφ_pm (posteriorMatchingStep (k := 2) μW)
      (measurable_permutedPosteriorMatchingStep _ _)
      (map_permutedPosteriorMatchingStep_of_noAtoms (Equiv.refl (Fin 2)) μW)
      hpm0_eq 0]
    have hae_set0 : (posteriorMatchingStep (k := 2) μW ⁻¹' {0}) =ᵐ[μW] Set.Ioo (0 : ℝ) (1 / 2) := by
      rw [ae_eq_set]
      refine ⟨?_, measure_mono_null (fun w hw ↦ by
        simp only [Set.mem_sdiff, Set.mem_preimage, Set.mem_singleton_iff] at hw
        exact (hw.2 (hpm_step_0 w hw.1)).elim) measure_empty⟩
      have hsub : (posteriorMatchingStep (k := 2) μW ⁻¹' {0}) \ Set.Ioo (0 : ℝ) (1 / 2) ⊆
          (Set.Icc (0 : ℝ) 1)ᶜ ∪ ({0, 1 / 2, 1} : Set ℝ) := by
        intro w ⟨hpre, hnot⟩
        by_cases hwI : w ∈ Set.Icc (0 : ℝ) 1
        · right
          simp only [Set.mem_Icc] at hwI
          simp only [Set.mem_Ioo, not_and_or, not_lt] at hnot
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          rcases eq_or_lt_of_le hwI.1 with rfl | hw0
          · exact Or.inl rfl
          · rcases hnot with h | h
            · linarith
            · rcases eq_or_lt_of_le h with rfl | hw12
              · exact Or.inr (Or.inl rfl)
              · rcases eq_or_lt_of_le hwI.2 with rfl | hw1
                · exact Or.inr (Or.inr rfl)
                · have h1 := hpm_step_1 w ⟨hw12, hw1⟩
                  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hpre
                  rw [hpre] at h1
                  exact absurd h1 (by decide)
        · exact Or.inl hwI
      refine measure_mono_null hsub (measure_union_null ?_ ?_)
      · dsimp only [μW]
        rw [Measure.restrict_apply' measurableSet_Icc, Set.compl_inter_self, measure_empty]
      · exact (Set.Finite.insert _ (Set.Finite.insert _ (Set.finite_singleton _))).measure_zero μW
    rw [setIntegral_congr_set hae_set0, hμW_Ioo 0 (1 / 2) le_rfl (by norm_num) (by norm_num)]
  have hb_pm_1 : condPosteriorMeanVec P_pm Prod.fst (fun s ω ↦ ω.2.2 s)
      (fun s ω ↦ ω.2.1 s) unif 0 Fin.elim0 1 = m0 + 1 / 4 := by
    rw [hb_formula φ_pm hφ_pm (posteriorMatchingStep (k := 2) μW)
      (measurable_permutedPosteriorMatchingStep _ _)
      (map_permutedPosteriorMatchingStep_of_noAtoms (Equiv.refl (Fin 2)) μW)
      hpm0_eq 1]
    have hae_set1 : (posteriorMatchingStep (k := 2) μW ⁻¹' {1}) =ᵐ[μW] Set.Ioo (1 / 2 : ℝ) 1 := by
      rw [ae_eq_set]
      refine ⟨?_, measure_mono_null (fun w hw ↦ by
        simp only [Set.mem_sdiff, Set.mem_preimage, Set.mem_singleton_iff] at hw
        exact (hw.2 (hpm_step_1 w hw.1)).elim) measure_empty⟩
      have hsub : (posteriorMatchingStep (k := 2) μW ⁻¹' {1}) \ Set.Ioo (1 / 2 : ℝ) 1 ⊆
          (Set.Icc (0 : ℝ) 1)ᶜ ∪ ({0, 1 / 2, 1} : Set ℝ) := by
        intro w ⟨hpre, hnot⟩
        by_cases hwI : w ∈ Set.Icc (0 : ℝ) 1
        · right
          simp only [Set.mem_Icc] at hwI
          simp only [Set.mem_Ioo, not_and_or, not_lt] at hnot
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          rcases eq_or_lt_of_le hwI.2 with rfl | hw1
          · exact Or.inr (Or.inr rfl)
          · rcases hnot with h | h
            · rcases eq_or_lt_of_le h with rfl | hw12
              · exact Or.inr (Or.inl rfl)
              · rcases eq_or_lt_of_le hwI.1 with rfl | hw0
                · exact Or.inl rfl
                · have h0 := hpm_step_0 w ⟨hw0, hw12⟩
                  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hpre
                  rw [hpre] at h0
                  exact absurd h0 (by decide)
            · linarith
        · exact Or.inl hwI
      refine measure_mono_null hsub (measure_union_null ?_ ?_)
      · dsimp only [μW]
        rw [Measure.restrict_apply' measurableSet_Icc, Set.compl_inter_self, measure_empty]
      · exact (Set.Finite.insert _ (Set.Finite.insert _ (Set.finite_singleton _))).measure_zero μW
    have h12 : ∫ w in Set.Ioo (1 / 2 : ℝ) 1, w = m0 + 1 / 4 := by
      have h := htrans (1 / 2)
      norm_num at h
      exact h
    rw [setIntegral_congr_set hae_set1, hμW_Ioo (1 / 2) 1 (by norm_num) (by norm_num) le_rfl, h12]
  rw [hb_alt_0, hb_alt_1, hb_pm_0, hb_pm_1] at hmmse_le
  nlinarith

/-- **Joint intended-domain non-vacuity witness for Theorem 3**: on the continuous uniform source
$W \sim \mathrm{Unif}([0, 1])$, the $3$-ary symmetric channel with crossover probability
$\varepsilon = 1/4$, and horizon $n = 2$, all standing and theorem hypotheses hold simultaneously
and `posteriorMatchingEncoder` achieves both information maximization and step-wise MMSE
optimality at every step $t \in \{0, 1\}$. -/
theorem exists_joint_intended_domain_witness :
    ∃ (μW : Measure ℝ) (_ : IsProbabilityMeasure μW) (_ : NullSingletonClass μW)
      (_ : MemLp id 2 μW) (κ : Kernel (Fin 3) (Fin 3)) (_ : IsMarkovKernel κ),
      SatisfiesTheorem3Conditions κ ∧
        posteriorMatchingEncoder (n := 2) μW κ ∈ infoMaxEncoders μW κ 2 ∧
        ∀ t : Fin 2, IsInfoMaxMMSEOptimal μW κ id
          (posteriorMatchingEncoder (n := 2) μW κ)
          (measurable_posteriorMatchingEncoder μW κ) t := by
  let μW : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
  have : IsProbabilityMeasure μW := isProbabilityMeasure_volume_Icc_zero_one
  have : NullSingletonClass μW := nullSingletonClass_volume_Icc_zero_one
  have hw2 : MemLp id 2 μW := memLp_id_volume_Icc_zero_one
  let κ : Kernel (Fin 3) (Fin 3) := kArySymmetricChannel 3 (1 / 4)
  have : IsMarkovKernel κ := isMarkovKernel_kArySymmetricChannel 3 (by norm_num) (by norm_num)
  have hT3 : SatisfiesTheorem3Conditions κ :=
    satisfiesTheorem3Conditions_kArySymmetricChannel (k := 3) (ε := 1 / 4)
      (by decide) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨μW, inferInstance, inferInstance, hw2, κ, inferInstance, hT3,
    posteriorMatching_mem_infoMaxEncoders μW κ (satisfiesTheorem3Conditions_iff.1 hT3).2.1,
    fun t ↦ posteriorMatching_isInfoMaxMMSEOptimal_kArySymmetric (k := 3) (ε := 1 / 4)
      (by decide) (by norm_num) (by norm_num) (by norm_num) μW hw2 t⟩

end SeparationAndNonVacuity

end Papers.arxiv_2606_09698


