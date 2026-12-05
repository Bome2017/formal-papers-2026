module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Labouriau, "Markov Properties of
   $k$-Record Processes via Order Statistics", arXiv:2607.11283v2,
   https://arxiv.org/abs/2607.11283. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_11283.OneDimProcess
public import Papers.arxiv_2607_11283.RecordTimes
import all Papers.arxiv_2607_11283.Defs
import TauCeti.Probability.Cdf

/-!
# The Markov Structure of the $k$-Record Process (Section 5)

This module formalizes Section 5 (`\label{sec:k-record-process}`) of Rodrigo Labouriau,
*Markov Properties of $k$-Record Processes via Order Statistics* (`arXiv:2607.11283v2`):

1. **Lemma 5.1 (`\label{lem:hitting-time-kernel}`)**: `firstHittingTimeAbove`,
   `pathFirstHittingTimeAbove`, `firstHittingTimeAbove_eq_iff_of_forall_ge`,
   `markovChainLaw_dirac_forall_eq_self`, `markovChainLaw_dirac_hittingTime_eq_and_mem`,
   `markovChainLaw_dirac_hittingValue_mem`, `markovChainLaw_dirac_real_hittingValue_mem`, and
   `measureReal_firstHittingTimeAbove_mem_of_hasLaw`.
2. **Theorem 5.2 (`\label{thm:k-record-kernel}`, `\label{eq:k-record-kernel}`)**: `kRecordKernel`,
   `isMarkovKernel_kRecordKernel`, `kRecordKernel_real_apply_of_cdf_lt_one` (Equation (4)),
   `kRecordKernel_real_eq_runningOrderStatKernel_div`,
   `markovChainLaw_dirac_hittingValue_runningOrderStatKernel`,
   `hasLaw_ordRecordValueUn_markovChainLaw`, `hasLaw_kRecordValue_markovChainLaw`, and
   `isMarkovChain_kRecordValue`.
3. **Consequences for Record Values (Section 5.2, Corollaries 5.3 & 5.4, Remark 5.5)**:
   `ae_strictMono_kRecordValueSeq` (Corollary 5.3), `condExp_kRecordValue_add_one` and
   `condExp_indicator_kRecordValue_add_one` (Corollary 5.4), and `kRecordKernel_Ioi_of_lt`
   (Remark 5.5).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped ENNReal Topology Finset

namespace Papers.arxiv_2607_11283

/-! ### 1. Lemma 5.1: First Hitting Time Above a Level for a Markov Chain with an Atom -/

/-- The first hitting time $\tau_x = \inf\{n \ge 1 : X_n > x\}$ of the open upper ray $(x, \infty)$
for a discrete-time real-valued process $(X_n)_{n \ge 0}$ (Lemma 5.1,
`\label{lem:hitting-time-kernel}`). -/
noncomputable def firstHittingTimeAbove {Ω : Type*} (X : ℕ → Ω → ℝ) (x : ℝ) (ω : Ω) : ℕ :=
  sInf {n : ℕ | 1 ≤ n ∧ x < X n ω}

theorem firstHittingTimeAbove_def {Ω : Type*} (X : ℕ → Ω → ℝ) (x : ℝ) :
    firstHittingTimeAbove X x = fun ω ↦ sInf {n : ℕ | 1 ≤ n ∧ x < X n ω} := by rfl

@[simp]
theorem firstHittingTimeAbove_apply {Ω : Type*} (X : ℕ → Ω → ℝ) (x : ℝ) (ω : Ω) :
    firstHittingTimeAbove X x ω = sInf {n : ℕ | 1 ≤ n ∧ x < X n ω} := by rfl

/-- The first hitting time $\tau_x(w) = \inf\{n \ge 1 : w_n > x\}$ on the canonical trajectory
space $\mathbb{N} \to \mathbb{R}$ (Lemma 5.1). -/
noncomputable def pathFirstHittingTimeAbove (x : ℝ) (w : ℕ → ℝ) : ℕ :=
  firstHittingTimeAbove (fun n (v : ℕ → ℝ) ↦ v n) x w

theorem pathFirstHittingTimeAbove_def (x : ℝ) :
    pathFirstHittingTimeAbove x = fun w : ℕ → ℝ ↦ sInf {n : ℕ | 1 ≤ n ∧ x < w n} := by rfl

@[simp]
theorem pathFirstHittingTimeAbove_apply (x : ℝ) (w : ℕ → ℝ) :
    pathFirstHittingTimeAbove x w = sInf {n : ℕ | 1 ≤ n ∧ x < w n} := by rfl

/-- Pathwise characterization of $\{\tau_x = n\}$ for $n \ge 1$ along any trajectory satisfying
$X_m(\omega) \ge x$ for $1 \le m < n$ (Lemma 5.1 proof, lines 773–777):
$$\{\tau_x = n\} = \{X_1 = x, \dots, X_{n-1} = x, X_n > x\}.$$ -/
theorem firstHittingTimeAbove_eq_iff_of_forall_ge {Ω : Type*} (X : ℕ → Ω → ℝ)
    (x : ℝ) {n : ℕ} (hn : 1 ≤ n) {ω : Ω}
    (hge : ∀ m, 1 ≤ m → m < n → x ≤ X m ω) :
    firstHittingTimeAbove X x ω = n ↔
      (∀ m, 1 ≤ m → m < n → X m ω = x) ∧ x < X n ω := by
  rw [firstHittingTimeAbove_apply]
  constructor
  · intro h
    have hmem : n ∈ {j : ℕ | 1 ≤ j ∧ x < X j ω} := by
      rw [← h]
      refine Nat.sInf_mem ?_
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Nat.sInf_empty] at h
      omega
    refine ⟨fun m hm1 hmn ↦ ?_, hmem.2⟩
    have hnot : m ∉ {j : ℕ | 1 ≤ j ∧ x < X j ω} :=
      Nat.notMem_of_lt_sInf (by simpa only [h] using hmn)
    simp only [Set.mem_ofPred_eq, not_and, not_lt] at hnot
    exact le_antisymm (hnot hm1) (hge m hm1 hmn)
  · rintro ⟨heq, hgt⟩
    have hn_mem : n ∈ {j : ℕ | 1 ≤ j ∧ x < X j ω} := ⟨hn, hgt⟩
    apply le_antisymm (Nat.sInf_le hn_mem)
    have hsInf_mem : sInf {j : ℕ | 1 ≤ j ∧ x < X j ω} ∈ {j : ℕ | 1 ≤ j ∧ x < X j ω} :=
      Nat.sInf_mem ⟨n, hn_mem⟩
    by_contra hlt
    push Not at hlt
    have hlt_x := hsInf_mem.2
    rw [heq _ hsInf_mem.1 hlt] at hlt_x
    exact lt_irrefl x hlt_x

private lemma measurable_pathFirstHittingTimeAbove (x : ℝ) :
    Measurable (pathFirstHittingTimeAbove x) := by
  classical
  have hP (j : ℕ) : MeasurableSet {w : ℕ → ℝ | 1 ≤ j ∧ x < w j} :=
    (MeasurableSet.const (1 ≤ j)).inter (measurableSet_lt measurable_const (measurable_pi_apply j))
  have hsingleton (m : ℕ) : MeasurableSet {w : ℕ → ℝ | pathFirstHittingTimeAbove x w = m} := by
    cases m with
    | zero =>
      have h0 : {w : ℕ → ℝ | pathFirstHittingTimeAbove x w = 0} =
          ⋂ j : ℕ, {w : ℕ → ℝ | 1 ≤ j ∧ x < w j}ᶜ := by
        ext w
        simp [pathFirstHittingTimeAbove_apply, Nat.sInf_eq_zero, Set.eq_empty_iff_forall_notMem]
      rw [h0]
      exact MeasurableSet.iInter fun j ↦ (hP j).compl
    | succ m =>
      have hm : {w : ℕ → ℝ | pathFirstHittingTimeAbove x w = m + 1} =
          {w : ℕ → ℝ | 1 ≤ m + 1 ∧ x < w (m + 1)} ∩
            ⋂ j : Fin (m + 1), {w : ℕ → ℝ | 1 ≤ j.1 ∧ x < w j.1}ᶜ := by
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff]
        constructor
        · intro h
          have hne : ({n : ℕ | 1 ≤ n ∧ x < w n}).Nonempty := by
            by_contra hempty
            rw [Set.not_nonempty_iff_eq_empty] at hempty
            rw [pathFirstHittingTimeAbove_apply, hempty, Nat.sInf_empty] at h; omega
          have hmem := Nat.sInf_mem hne
          rw [← pathFirstHittingTimeAbove_apply, h] at hmem
          refine ⟨hmem, fun j hj ↦ ?_⟩
          have hlt : j.1 < sInf {n : ℕ | 1 ≤ n ∧ x < w n} := by
            rw [← pathFirstHittingTimeAbove_apply, h]; exact j.isLt
          exact Nat.notMem_of_lt_sInf hlt hj
        · rintro ⟨hmem, hnot⟩
          apply le_antisymm (Nat.sInf_le hmem)
          have hsInf_mem : pathFirstHittingTimeAbove x w ∈ {j : ℕ | 1 ≤ j ∧ x < w j} :=
            Nat.sInf_mem ⟨m + 1, hmem⟩
          by_contra hlt
          push Not at hlt
          exact hnot ⟨pathFirstHittingTimeAbove x w, hlt⟩ hsInf_mem
      rw [hm]
      exact (hP (m + 1)).inter (MeasurableSet.iInter fun j ↦ (hP j.1).compl)
  intro s _
  have hpre : pathFirstHittingTimeAbove x ⁻¹' s =
      ⋃ m : ℕ, if m ∈ s then {w : ℕ → ℝ | pathFirstHittingTimeAbove x w = m} else ∅ := by
    ext w
    simp only [Set.mem_preimage, Set.mem_iUnion]
    exact ⟨fun h ↦ ⟨pathFirstHittingTimeAbove x w, by simp only [h, ↓reduceIte, Set.mem_ofPred_eq]⟩,
      fun ⟨m, hm⟩ ↦ by
        by_cases hms : m ∈ s
        · simp only [hms, ↓reduceIte, Set.mem_ofPred_eq] at hm; exact hm.symm ▸ hms
        · simp only [hms, ↓reduceIte, Set.mem_empty_iff_false] at hm⟩
  rw [hpre]
  refine MeasurableSet.iUnion fun m ↦ ?_
  split_ifs
  · exact hsingleton m
  · exact MeasurableSet.empty

@[fun_prop]
theorem measurable_firstHittingTimeAbove {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} (hX : ∀ n, Measurable (X n)) (x : ℝ) :
    Measurable (firstHittingTimeAbove X x) :=
  (measurable_pathFirstHittingTimeAbove x).comp (measurable_pi_iff.mpr hX)

/-- One-step prefix extension identity for a Markov chain started at $x$:
for any $m \in \mathbb{N}$ and Borel set $C \subseteq \mathbb{R}$,
$$\mathbb{P}_x((\forall i \le m,\; w_i = x) \wedge w_{m+1} \in C)
  = \mathbb{P}_x(\forall i \le m,\; w_i = x) \cdot Q(x, C).$$ -/
theorem markovChainLaw_dirac_forall_eq_and_succ_mem (Q : Kernel ℝ ℝ) [IsMarkovKernel Q]
    (x : ℝ) (m : ℕ) {C : Set ℝ} (hC : MeasurableSet C) :
    TauCeti.Probability.markovChainLaw (Measure.dirac x) Q
        {w : ℕ → ℝ | (∀ i ≤ m, w i = x) ∧ w (m + 1) ∈ C} =
      TauCeti.Probability.markovChainLaw (Measure.dirac x) Q
        {w : ℕ → ℝ | ∀ i ≤ m, w i = x} * Q x C := by
  let Pₓ := TauCeti.Probability.markovChainLaw (Measure.dirac x) Q
  let A : Set (Fin (m + 1) → ℝ) := Set.univ.pi fun _ ↦ {x}
  have hA : MeasurableSet A := MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton x
  have hpreA : (fun (w : ℕ → ℝ) (i : Fin (m + 1)) ↦ w i.1) ⁻¹' A =
      {w : ℕ → ℝ | ∀ i ≤ m, w i = x} := by
    ext w
    simp only [A, Set.mem_preimage, Set.mem_univ_pi, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    exact ⟨fun h i hi ↦ h ⟨i, Nat.lt_succ_of_le hi⟩, fun h i ↦ h i.1 (Nat.le_of_lt_succ i.isLt)⟩
  have hpreAC : (fun w : ℕ → ℝ ↦ ((fun i : Fin (m + 1) ↦ w i.1), w (m + 1))) ⁻¹' (A ×ˢ C) =
      {w : ℕ → ℝ | (∀ i ≤ m, w i = x) ∧ w (m + 1) ∈ C} := by
    ext w
    change w ∈ (fun (w : ℕ → ℝ) (i : Fin (m + 1)) ↦ w i.1) ⁻¹' A ∧ w (m + 1) ∈ C ↔ _
    rw [hpreA]; rfl
  have hmeas_pref : Measurable (fun (w : ℕ → ℝ) (i : Fin (m + 1)) ↦ w i.1) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  have hmeas_pair : Measurable (fun w : ℕ → ℝ ↦ ((fun i : Fin (m + 1) ↦ w i.1), w (m + 1))) :=
    hmeas_pref.prodMk (measurable_pi_apply (m + 1))
  rw [← hpreAC, ← Measure.map_apply hmeas_pair (hA.prod hC),
    TauCeti.Probability.markovChainLaw_map_prefix_succ_eq_compProd (Measure.dirac x) Q m,
    Measure.compProd_apply (hA.prod hC)]
  have hcongr :
      ∫⁻ u in A, Q (u (Fin.last m)) C ∂(Pₓ.map fun (w : ℕ → ℝ) (i : Fin (m + 1)) ↦ w i.1) =
        ∫⁻ _ in A, Q x C ∂(Pₓ.map fun (w : ℕ → ℝ) (i : Fin (m + 1)) ↦ w i.1) :=
    setLIntegral_congr_fun hA fun u hu ↦ by rw [hu (Fin.last m) trivial]
  change ∫⁻ u, Q (u (Fin.last m)) (Prod.mk u ⁻¹' (A ×ˢ C))
      ∂(Pₓ.map fun (w : ℕ → ℝ) (i : Fin (m + 1)) ↦ w i.1) = _
  have hind : (fun u : Fin (m + 1) → ℝ ↦ Q (u (Fin.last m)) (Prod.mk u ⁻¹' (A ×ˢ C))) =
      A.indicator (fun u ↦ Q (u (Fin.last m)) C) := by
    funext u
    by_cases hu : u ∈ A
    · rw [Set.indicator_of_mem hu, show Prod.mk u ⁻¹' (A ×ˢ C) = C by ext z; simp [hu]]
    · rw [Set.indicator_of_notMem hu, show Prod.mk u ⁻¹' (A ×ˢ C) = ∅ by ext z; simp [hu],
        measure_empty]
  rw [hind, lintegral_indicator hA, hcongr, setLIntegral_const,
    Measure.map_apply hmeas_pref hA, hpreA, mul_comm]

/-- Under $\mathbb{P}_x = \text{markovChainLaw }(\text{Measure.dirac } x)\, Q$, the probability of
remaining at $x$ up to time $m$ is $Q(x, \{x\})^m$ (Lemma 5.1 proof, lines 779–783). -/
theorem markovChainLaw_dirac_forall_eq_self (Q : Kernel ℝ ℝ) [IsMarkovKernel Q]
    (x : ℝ) (m : ℕ) :
    TauCeti.Probability.markovChainLaw (Measure.dirac x) Q
        {w : ℕ → ℝ | ∀ i ≤ m, w i = x} = (Q x {x}) ^ m := by
  induction m with
  | zero =>
    have h0 : {w : ℕ → ℝ | ∀ i ≤ 0, w i = x} = (fun w : ℕ → ℝ ↦ w 0) ⁻¹' {x} := by ext w; simp
    rw [h0, pow_zero, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton x),
      TauCeti.Probability.markovChainLaw_map_eval_zero,
      Measure.dirac_apply' x (measurableSet_singleton x),
      Set.indicator_of_mem (Set.mem_singleton x), Pi.one_apply]
  | succ m ih =>
    have hset : {w : ℕ → ℝ | ∀ i ≤ m + 1, w i = x} =
        {w : ℕ → ℝ | (∀ i ≤ m, w i = x) ∧ w (m + 1) ∈ ({x} : Set ℝ)} := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      refine ⟨fun h ↦ ⟨fun i hi ↦ h i (Nat.le_succ_of_le hi), h (m + 1) le_rfl⟩,
        fun ⟨h1, h2⟩ i hi ↦ (Nat.of_le_succ hi).elim (h1 i) (fun h ↦ h ▸ h2)⟩
    rw [hset, markovChainLaw_dirac_forall_eq_and_succ_mem Q x m (measurableSet_singleton x),
      ih, pow_succ]

/-- In Lemma 5.1, when $Q(x, \{x\}) + Q(x, (x, \infty)) = 1$, for every $m \ge 0$ and every
Borel set $A \subseteq (x, \infty)$,
$$\mathbb{P}_x(\tau_x = m + 1, X_{m+1} \in A) = Q(x, \{x\})^m \, Q(x, A)$$
(Lemma 5.1 proof, Equation at line 781). -/
theorem markovChainLaw_dirac_hittingTime_eq_and_mem (Q : Kernel ℝ ℝ) [IsMarkovKernel Q]
    {x : ℝ} (hsupp : Q x {x} + Q x (Set.Ioi x) = 1) (m : ℕ)
    {A : Set ℝ} (hA : MeasurableSet A) (hA_sub : A ⊆ Set.Ioi x) :
    TauCeti.Probability.markovChainLaw (Measure.dirac x) Q
        {w : ℕ → ℝ | pathFirstHittingTimeAbove x w = m + 1 ∧ w (m + 1) ∈ A} =
      (Q x {x}) ^ m * Q x A := by
  let Pₓ := TauCeti.Probability.markovChainLaw (Measure.dirac x) Q
  have hIio0 : Q x (Set.Iio x) = 0 := by
    have hdisj1 : Disjoint ({x} : Set ℝ) (Set.Ioi x) :=
      Set.disjoint_singleton_left.mpr (Set.notMem_Ioi.mpr le_rfl)
    have hIci : Q x (Set.Ici x) = 1 := by
      have hunion : ({x} : Set ℝ) ∪ Set.Ioi x = Set.Ici x := by ext y; simp [le_iff_eq_or_lt]
      rw [← hunion, measure_union hdisj1 measurableSet_Ioi, hsupp]
    have hdisj2 : Disjoint (Set.Iio x) (Set.Ici x) := Set.Iio_disjoint_Ici le_rfl
    have htotal : Q x (Set.Iio x) + Q x (Set.Ici x) = 0 + 1 := by
      rw [← measure_union hdisj2 measurableSet_Ici, Set.Iio_union_Ici, measure_univ, zero_add]
    rw [hIci] at htotal
    exact (ENNReal.add_left_inj ENNReal.one_ne_top).mp htotal
  have hnull_w0 : Pₓ {w : ℕ → ℝ | w 0 ≠ x} = 0 :=
    ae_iff.mp (TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero (κ := Q) x)
  have hnull_lt (j : ℕ) : Pₓ {w : ℕ → ℝ | (∀ i ≤ j, w i = x) ∧ w (j + 1) < x} = 0 := by
    change Pₓ {w : ℕ → ℝ | (∀ i ≤ j, w i = x) ∧ w (j + 1) ∈ Set.Iio x} = 0
    rw [markovChainLaw_dirac_forall_eq_and_succ_mem Q x j measurableSet_Iio, hIio0, mul_zero]
  let E_hit : Set (ℕ → ℝ) :=
    {w : ℕ → ℝ | pathFirstHittingTimeAbove x w = m + 1 ∧ w (m + 1) ∈ A}
  let E_stay : Set (ℕ → ℝ) :=
    {w : ℕ → ℝ | (∀ i ≤ m, w i = x) ∧ w (m + 1) ∈ A}
  let N_bad : Set (ℕ → ℝ) :=
    {w : ℕ → ℝ | w 0 ≠ x} ∪
      ⋃ j ∈ Finset.range m, {w : ℕ → ℝ | (∀ i ≤ j, w i = x) ∧ w (j + 1) < x}
  have hN_bad0 : Pₓ N_bad = 0 :=
    measure_union_null hnull_w0
      ((measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun j _ ↦ hnull_lt j)
  have hsub1 : E_stay ⊆ E_hit := by
    intro w ⟨hstay, hwA⟩
    refine ⟨?_, hwA⟩
    change firstHittingTimeAbove (fun n (v : ℕ → ℝ) ↦ v n) x w = m + 1
    rw [firstHittingTimeAbove_eq_iff_of_forall_ge (fun n (v : ℕ → ℝ) ↦ v n) x (Nat.succ_pos m)
      (fun j _ hjm ↦ (hstay j (Nat.le_of_lt_succ hjm)).ge)]
    exact ⟨fun j _ hjm ↦ hstay j (Nat.le_of_lt_succ hjm), hA_sub hwA⟩
  have hsub2 : E_hit ⊆ E_stay ∪ N_bad := by
    intro w ⟨hhit, hwA⟩
    by_cases hstay : ∀ i ≤ m, w i = x
    · exact Or.inl ⟨hstay, hwA⟩
    · right
      push Not at hstay
      let j₀ := Nat.find hstay
      have hj₀_le : j₀ ≤ m := (Nat.find_spec hstay).1
      have hj₀_ne : w j₀ ≠ x := (Nat.find_spec hstay).2
      rcases Nat.eq_zero_or_pos j₀ with h0 | hj₀_pos
      · exact Or.inl (h0 ▸ hj₀_ne)
      · right
        have hj₀_sub : j₀ - 1 < m := by omega
        refine Set.mem_biUnion (Finset.mem_range.mpr hj₀_sub) ⟨fun i hi ↦ ?_, ?_⟩
        · by_contra hne
          exact Nat.find_min hstay (by omega : i < j₀) ⟨by omega, hne⟩
        · have hlt_sInf : j₀ < sInf {n : ℕ | 1 ≤ n ∧ x < w n} := by
            rw [← pathFirstHittingTimeAbove_apply, hhit]; omega
          have hj₀_not : j₀ ∉ {n : ℕ | 1 ≤ n ∧ x < w n} := Nat.notMem_of_lt_sInf hlt_sInf
          simp only [Set.mem_ofPred_eq, not_and, not_lt] at hj₀_not
          have hle_x : w j₀ ≤ x := hj₀_not hj₀_pos
          have hidx : j₀ - 1 + 1 = j₀ := by omega
          rw [hidx]
          exact lt_of_le_of_ne hle_x hj₀_ne
  have hP_eq : Pₓ E_hit = Pₓ E_stay :=
    le_antisymm
      ((measure_mono hsub2).trans ((measure_union_le E_stay N_bad).trans
        (by rw [hN_bad0, add_zero])))
      (measure_mono hsub1)
  rw [hP_eq, markovChainLaw_dirac_forall_eq_and_succ_mem Q x m hA,
    markovChainLaw_dirac_forall_eq_self Q x m]

/-- **Lemma 5.1 (`\label{lem:hitting-time-kernel}`, `ℝ≥0∞` path-law form)**:
Let $Q$ be a Markov transition kernel on $\mathbb{R}$ and $x \in \mathbb{R}$ such that
$Q(x, \{x\}) + Q(x, (x, \infty)) = 1$ and $Q(x, (x, \infty)) > 0$. Then for every Borel set
$A \subseteq (x, \infty)$,
$$\mathbb{P}_x(X_{\tau_x} \in A) = \frac{Q(x, A)}{Q(x, (x, \infty))}.$$ -/
theorem markovChainLaw_dirac_hittingValue_mem (Q : Kernel ℝ ℝ) [IsMarkovKernel Q]
    {x : ℝ} (hsupp : Q x {x} + Q x (Set.Ioi x) = 1) (hpos : 0 < Q x (Set.Ioi x))
    {A : Set ℝ} (hA : MeasurableSet A) (hA_sub : A ⊆ Set.Ioi x) :
    TauCeti.Probability.markovChainLaw (Measure.dirac x) Q
        {w : ℕ → ℝ | w (pathFirstHittingTimeAbove x w) ∈ A} =
      Q x A / Q x (Set.Ioi x) := by
  let Pₓ := TauCeti.Probability.markovChainLaw (Measure.dirac x) Q
  have hgeom : (∑' m : ℕ, (Q x {x}) ^ m) = (Q x (Set.Ioi x))⁻¹ := by
    rw [ENNReal.tsum_geometric]
    congr 1
    exact ENNReal.sub_eq_of_eq_add_rev (measure_ne_top (Q x) {x}) hsupp.symm
  have htau0 : Pₓ {w : ℕ → ℝ | pathFirstHittingTimeAbove x w = 0} = 0 := by
    have hdisj_m : Pairwise (Disjoint on fun m : ℕ ↦
        {w : ℕ → ℝ | pathFirstHittingTimeAbove x w = m + 1}) := fun m₁ m₂ hne ↦
      Set.disjoint_left.mpr fun w h1 h2 ↦ hne (Nat.succ.inj (h1.symm.trans h2))
    have hmeas_m (m : ℕ) :
        MeasurableSet {w : ℕ → ℝ | pathFirstHittingTimeAbove x w = m + 1} :=
      (measurable_pathFirstHittingTimeAbove x) (measurableSet_singleton (m + 1))
    have hsum1 : Pₓ (⋃ m : ℕ, {w : ℕ → ℝ | pathFirstHittingTimeAbove x w = m + 1}) = 1 := by
      rw [measure_iUnion hdisj_m hmeas_m]
      have hterm (m : ℕ) :
          Pₓ {w : ℕ → ℝ | pathFirstHittingTimeAbove x w = m + 1} =
            (Q x {x}) ^ m * Q x (Set.Ioi x) := by
        have heq : {w : ℕ → ℝ | pathFirstHittingTimeAbove x w = m + 1} =
            {w : ℕ → ℝ | pathFirstHittingTimeAbove x w = m + 1 ∧ w (m + 1) ∈ Set.Ioi x} := by
          ext w
          simp only [Set.mem_ofPred_eq, Set.mem_Ioi]
          refine ⟨fun h ↦ ⟨h, ?_⟩, And.left⟩
          have hne : ({n : ℕ | 1 ≤ n ∧ x < w n}).Nonempty := by
            by_contra hempty
            rw [Set.not_nonempty_iff_eq_empty] at hempty
            rw [pathFirstHittingTimeAbove_apply, hempty, Nat.sInf_empty] at h
            omega
          have hmem := Nat.sInf_mem hne
          rw [← pathFirstHittingTimeAbove_apply, h] at hmem
          exact hmem.2
        rw [heq]
        exact markovChainLaw_dirac_hittingTime_eq_and_mem Q hsupp m measurableSet_Ioi Subset.rfl
      simp_rw [hterm, ENNReal.tsum_mul_right, hgeom]
      exact ENNReal.inv_mul_cancel hpos.ne' (measure_ne_top (Q x) _)
    have hdisj0 : Disjoint {w : ℕ → ℝ | pathFirstHittingTimeAbove x w = 0}
        (⋃ m : ℕ, {w : ℕ → ℝ | pathFirstHittingTimeAbove x w = m + 1}) := by
      refine Set.disjoint_left.mpr fun w h0 hm ↦ ?_
      rcases Set.mem_iUnion.mp hm with ⟨m, hm⟩
      exact Nat.succ_ne_zero m (hm.symm.trans h0)
    have htotal : Pₓ {w : ℕ → ℝ | pathFirstHittingTimeAbove x w = 0} +
        Pₓ (⋃ m : ℕ, {w : ℕ → ℝ | pathFirstHittingTimeAbove x w = m + 1}) ≤ 0 + 1 := by
      rw [← measure_union hdisj0 (MeasurableSet.iUnion hmeas_m), zero_add]
      exact (measure_mono (Set.subset_univ _)).trans (by rw [measure_univ])
    rw [hsum1] at htotal
    exact nonpos_iff_eq_zero.mp ((ENNReal.add_le_add_iff_right ENNReal.one_ne_top).mp htotal)
  have hunion : {w : ℕ → ℝ | w (pathFirstHittingTimeAbove x w) ∈ A} =
      ({w : ℕ → ℝ | pathFirstHittingTimeAbove x w = 0 ∧ w 0 ∈ A} ∪
        ⋃ m : ℕ, {w : ℕ → ℝ | pathFirstHittingTimeAbove x w = m + 1 ∧ w (m + 1) ∈ A}) := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion]
    rcases Nat.eq_zero_or_pos (pathFirstHittingTimeAbove x w) with h0 | hgt
    · rw [h0]
      exact ⟨fun h ↦ Or.inl ⟨rfl, h⟩,
        fun h ↦ h.elim And.right fun ⟨m, hm, _⟩ ↦ (Nat.succ_ne_zero m hm.symm).elim⟩
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hgt.ne'
      rw [hm]
      exact ⟨fun h ↦ Or.inr ⟨m, rfl, h⟩,
        fun h ↦ h.elim (fun ⟨h0, _⟩ ↦ (Nat.succ_ne_zero m h0).elim)
          fun ⟨m', hm', h⟩ ↦ (Nat.succ.inj hm') ▸ h⟩
  have hnull0 : Pₓ {w : ℕ → ℝ | pathFirstHittingTimeAbove x w = 0 ∧ w 0 ∈ A} = 0 :=
    measure_mono_null (fun _ hw ↦ hw.1) htau0
  have hdisj_A : Pairwise (Disjoint on fun m : ℕ ↦
      {w : ℕ → ℝ | pathFirstHittingTimeAbove x w = m + 1 ∧ w (m + 1) ∈ A}) := fun m₁ m₂ hne ↦
    Set.disjoint_left.mpr fun w h1 h2 ↦ hne (Nat.succ.inj (h1.1.symm.trans h2.1))
  have hmeas_A (m : ℕ) :
      MeasurableSet {w : ℕ → ℝ | pathFirstHittingTimeAbove x w = m + 1 ∧ w (m + 1) ∈ A} :=
    ((measurable_pathFirstHittingTimeAbove x) (measurableSet_singleton (m + 1))).inter
      (hA.preimage (measurable_pi_apply (m + 1)))
  have hP_union : Pₓ ({w : ℕ → ℝ | pathFirstHittingTimeAbove x w = 0 ∧ w 0 ∈ A} ∪
      ⋃ m : ℕ, {w : ℕ → ℝ | pathFirstHittingTimeAbove x w = m + 1 ∧ w (m + 1) ∈ A}) =
      Pₓ (⋃ m : ℕ, {w : ℕ → ℝ | pathFirstHittingTimeAbove x w = m + 1 ∧ w (m + 1) ∈ A}) :=
    le_antisymm ((measure_union_le _ _).trans (by rw [hnull0, zero_add]))
      (measure_mono Set.subset_union_right)
  change Pₓ {w : ℕ → ℝ | w (pathFirstHittingTimeAbove x w) ∈ A} = _
  rw [hunion, hP_union, measure_iUnion hdisj_A hmeas_A,
    tsum_congr fun m ↦ markovChainLaw_dirac_hittingTime_eq_and_mem Q hsupp m hA hA_sub,
    ENNReal.tsum_mul_right, hgeom, div_eq_mul_inv, mul_comm]

/-- **Lemma 5.1 (`\label{lem:hitting-time-kernel}`, real-valued canonical path-law form)**:
If $Q(x, \{x\}) = p \in [0, 1)$ and $Q(x, (x, \infty)) = 1 - p > 0$, then for every Borel set
$A \subseteq (x, \infty)$,
$$\mathbb{P}_x(X_{\tau_x} \in A) = \frac{Q(x, A)}{Q(x, (x, \infty))}.$$ -/
theorem markovChainLaw_dirac_real_hittingValue_mem (Q : Kernel ℝ ℝ) [IsMarkovKernel Q]
    {x : ℝ} (hsupp : (Q x).real {x} + (Q x).real (Set.Ioi x) = 1)
    (hpos : 0 < (Q x).real (Set.Ioi x))
    {A : Set ℝ} (hA : MeasurableSet A) (hA_sub : A ⊆ Set.Ioi x) :
    (TauCeti.Probability.markovChainLaw (Measure.dirac x) Q).real
        {w : ℕ → ℝ | w (pathFirstHittingTimeAbove x w) ∈ A} =
      (Q x).real A / (Q x).real (Set.Ioi x) := by
  have hsupp_enn : Q x {x} + Q x (Set.Ioi x) = 1 := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top (Q x) {x}),
      ← ENNReal.ofReal_toReal (measure_ne_top (Q x) (Set.Ioi x)),
      ← measureReal_def, ← measureReal_def,
      ← ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg, hsupp, ENNReal.ofReal_one]
  have hpos_enn : 0 < Q x (Set.Ioi x) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top (Q x) (Set.Ioi x)), ← measureReal_def]
    exact ENNReal.ofReal_pos.mpr hpos
  rw [measureReal_def, markovChainLaw_dirac_hittingValue_mem Q hsupp_enn hpos_enn hA hA_sub,
    ENNReal.toReal_div, measureReal_def, measureReal_def]

/-- **Lemma 5.1 (`\label{lem:hitting-time-kernel}`, general process form)**:
For any time-homogeneous Markov chain $(X_n)_{n \ge 0}$ started at $x$ with transition kernel $Q$
(`HasLaw (fun ω n ↦ X n ω) (markovChainLaw (Measure.dirac x) Q) P`) satisfying
$Q(x, \{x\}) + Q(x, (x, \infty)) = 1$ and $Q(x, (x, \infty)) > 0$, and every Borel set
$A \subseteq (x, \infty)$,
$$\mathbb{P}(X_{\tau_x} \in A) = \frac{Q(x, A)}{Q(x, (x, \infty))}.$$ -/
theorem measureReal_firstHittingTimeAbove_mem_of_hasLaw
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : ∀ n, Measurable (X n)) {Q : Kernel ℝ ℝ} [IsMarkovKernel Q] {x : ℝ}
    (hlaw : HasLaw (fun ω n ↦ X n ω) (TauCeti.Probability.markovChainLaw (Measure.dirac x) Q) P)
    (hsupp : (Q x).real {x} + (Q x).real (Set.Ioi x) = 1)
    (hpos : 0 < (Q x).real (Set.Ioi x))
    {A : Set ℝ} (hA : MeasurableSet A) (hA_sub : A ⊆ Set.Ioi x) :
    P.real {ω | X (firstHittingTimeAbove X x ω) ω ∈ A} =
      (Q x).real A / (Q x).real (Set.Ioi x) := by
  have hval_meas : Measurable (fun w : ℕ → ℝ ↦ w (pathFirstHittingTimeAbove x w)) := by
    intro s hs
    have hpre : (fun w : ℕ → ℝ ↦ w (pathFirstHittingTimeAbove x w)) ⁻¹' s =
        ⋃ m : ℕ, pathFirstHittingTimeAbove x ⁻¹' {m} ∩ (fun w : ℕ → ℝ ↦ w m) ⁻¹' s := by
      ext w; simp
    rw [hpre]
    exact MeasurableSet.iUnion fun m ↦
      ((measurable_pathFirstHittingTimeAbove x (measurableSet_singleton m)).inter
        (hs.preimage (measurable_pi_apply m)))
  have hpre_eq : {ω | X (firstHittingTimeAbove X x ω) ω ∈ A} =
      (fun ω n ↦ X n ω) ⁻¹' ((fun w : ℕ → ℝ ↦ w (pathFirstHittingTimeAbove x w)) ⁻¹' A) := rfl
  rw [hpre_eq, measureReal_def,
    ← Measure.map_apply (measurable_pi_iff.mpr hX) (hA.preimage hval_meas),
    hlaw.map_eq, ← measureReal_def]
  exact markovChainLaw_dirac_real_hittingValue_mem Q hsupp hpos hA hA_sub

/-! ### 2. Transition Kernel $K_k$ of the $k$-Record Process (Theorem 5.2) -/

/-- **Theorem 5.2 (`\label{thm:k-record-kernel}`, `\label{eq:k-record-kernel}`)**:
The transition kernel $K_k$ of the $k$-record value process $(R_n^{(k)})_{n \ge 1}$:
for $x \in \mathbb{R}$ with $F(x) = \text{cdf }\mu(x) < 1$ and $A \in \mathcal{B}(\mathbb{R})$,
$$K_k(x, A) = \int_{A \cap (x, \infty)} \frac{k\,(1 - F(y))^{k-1}}{(1 - F(x))^k}\, dF(y)$$
(and `Measure.dirac x` at points where $F(x) = 1$, which have probability zero for $R_n^{(k)}$
under continuous $F$). -/
noncomputable def kRecordKernel (μ : Measure ℝ) (k : ℕ) : Kernel ℝ ℝ where
  toFun x :=
    if cdf μ x < 1 then
      (μ.restrict (Set.Ioi x)).withDensity (fun y ↦
        ENNReal.ofReal ((k : ℝ) * (1 - cdf μ y) ^ (k - 1) / (1 - cdf μ x) ^ k))
    else Measure.dirac x
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
    let g : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal ((k : ℝ) * (1 - cdf μ y) ^ (k - 1))
    have hg : Measurable g :=
      (measurable_const.mul
        ((measurable_const.sub (monotone_cdf μ).measurable).pow_const (k - 1))).ennreal_ofReal
    have hanti : Antitone (fun x : ℝ ↦ ∫⁻ y in A ∩ Set.Ioi x, g y ∂μ) := fun x₁ x₂ hx ↦
      lintegral_mono_set (Set.inter_subset_inter_right A (Set.Ioi_subset_Ioi hx))
    have hbranch1 : Measurable fun x : ℝ ↦
        ((μ.restrict (Set.Ioi x)).withDensity (fun y ↦
          ENNReal.ofReal ((k : ℝ) * (1 - cdf μ y) ^ (k - 1) / (1 - cdf μ x) ^ k))) A := by
      have hfactor : (fun x : ℝ ↦
          ((μ.restrict (Set.Ioi x)).withDensity (fun y ↦
            ENNReal.ofReal ((k : ℝ) * (1 - cdf μ y) ^ (k - 1) / (1 - cdf μ x) ^ k))) A) =
          fun x : ℝ ↦ ENNReal.ofReal (((1 - cdf μ x) ^ k)⁻¹) * ∫⁻ y in A ∩ Set.Ioi x, g y ∂μ := by
        funext x
        rw [withDensity_apply _ hA, Measure.restrict_restrict hA, ← lintegral_const_mul _ hg]
        refine lintegral_congr fun y ↦ ?_
        rw [div_eq_inv_mul, ENNReal.ofReal_mul
          (inv_nonneg.mpr (pow_nonneg (sub_nonneg.mpr (cdf_le_one μ x)) k))]
      rw [hfactor]
      exact (((measurable_const.sub (monotone_cdf μ).measurable).pow_const
        k).inv.ennreal_ofReal).mul hanti.measurable
    have hbranch2 : Measurable fun x : ℝ ↦ Measure.dirac x A := by
      rw [show (fun x : ℝ ↦ Measure.dirac x A) = A.indicator 1 from
        funext fun x ↦ Measure.dirac_apply' x hA]
      exact measurable_const.indicator hA
    have hite : (fun x : ℝ ↦
        (if cdf μ x < 1 then
          (μ.restrict (Set.Ioi x)).withDensity (fun y ↦
            ENNReal.ofReal ((k : ℝ) * (1 - cdf μ y) ^ (k - 1) / (1 - cdf μ x) ^ k))
        else Measure.dirac x) A) =
        fun x : ℝ ↦ if cdf μ x < 1 then
          ((μ.restrict (Set.Ioi x)).withDensity (fun y ↦
            ENNReal.ofReal ((k : ℝ) * (1 - cdf μ y) ^ (k - 1) / (1 - cdf μ x) ^ k))) A
        else Measure.dirac x A := by funext x; split_ifs <;> rfl
    rw [hite]
    exact Measurable.ite (measurableSet_lt (monotone_cdf μ).measurable measurable_const)
      hbranch1 hbranch2

theorem kRecordKernel_def (μ : Measure ℝ) (k : ℕ) :
    (kRecordKernel μ k : ℝ → Measure ℝ) = fun x ↦
      if cdf μ x < 1 then
        (μ.restrict (Set.Ioi x)).withDensity (fun y ↦
          ENNReal.ofReal ((k : ℝ) * (1 - cdf μ y) ^ (k - 1) / (1 - cdf μ x) ^ k))
      else Measure.dirac x := by rfl

@[simp]
theorem kRecordKernel_apply (μ : Measure ℝ) (k : ℕ) (x : ℝ) :
    kRecordKernel μ k x =
      if cdf μ x < 1 then
        (μ.restrict (Set.Ioi x)).withDensity (fun y ↦
          ENNReal.ofReal ((k : ℝ) * (1 - cdf μ y) ^ (k - 1) / (1 - cdf μ x) ^ k))
      else Measure.dirac x := by rfl

theorem kRecordKernel_apply_of_cdf_lt_one (μ : Measure ℝ) (k : ℕ) {x : ℝ} (hx : cdf μ x < 1) :
    kRecordKernel μ k x =
      (μ.restrict (Set.Ioi x)).withDensity (fun y ↦
        ENNReal.ofReal ((k : ℝ) * (1 - cdf μ y) ^ (k - 1) / (1 - cdf μ x) ^ k)) := by
  simp [kRecordKernel_apply, hx]

theorem kRecordKernel_apply_measurableSet_of_cdf_lt_one (μ : Measure ℝ) (k : ℕ)
    {x : ℝ} (hx : cdf μ x < 1) {A : Set ℝ} (hA : MeasurableSet A) :
    kRecordKernel μ k x A =
      ∫⁻ y in A ∩ Set.Ioi x,
        ENNReal.ofReal ((k : ℝ) * (1 - cdf μ y) ^ (k - 1) / (1 - cdf μ x) ^ k) ∂μ := by
  rw [kRecordKernel_apply_of_cdf_lt_one μ k hx, withDensity_apply _ hA,
    Measure.restrict_restrict hA]

private lemma integrable_kRecordKernel_density (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (k : ℕ) (x : ℝ) :
    Integrable (fun y : ℝ ↦ (k : ℝ) * (1 - cdf μ y) ^ (k - 1) / (1 - cdf μ x) ^ k) μ := by
  have hmeas : Measurable (fun y : ℝ ↦ (k : ℝ) * (1 - cdf μ y) ^ (k - 1) / (1 - cdf μ x) ^ k) :=
    ((measurable_const.mul ((measurable_const.sub (monotone_cdf μ).measurable).pow_const
      (k - 1))).div measurable_const)
  refine ⟨hmeas.aestronglyMeasurable,
    .of_bounded (C := (k : ℝ) / |(1 - cdf μ x) ^ k|) (Eventually.of_forall fun y ↦ ?_)⟩
  have h0 : 0 ≤ 1 - cdf μ y := sub_nonneg.mpr (cdf_le_one μ y)
  have hpow : (1 - cdf μ y) ^ (k - 1) ≤ 1 := pow_le_one₀ h0 (sub_le_self 1 (cdf_nonneg μ y))
  rw [Real.norm_eq_abs, abs_div, abs_mul, Nat.abs_cast, abs_of_nonneg (pow_nonneg h0 (k - 1))]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (Nat.cast_nonneg k) hpow) (abs_nonneg _)

theorem setLIntegral_kRecordKernel_density_eq_ofReal_setIntegral
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (k : ℕ) (x : ℝ) (S : Set ℝ) :
    ∫⁻ y in S, ENNReal.ofReal ((k : ℝ) * (1 - cdf μ y) ^ (k - 1) / (1 - cdf μ x) ^ k) ∂μ =
      ENNReal.ofReal (∫ y in S, (k : ℝ) * (1 - cdf μ y) ^ (k - 1) / (1 - cdf μ x) ^ k ∂μ) :=
  (ofReal_integral_eq_lintegral_ofReal
    (integrable_kRecordKernel_density μ k x).integrableOn
    (Eventually.of_forall fun y ↦ div_nonneg
      (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg (sub_nonneg.mpr (cdf_le_one μ y)) _))
      (pow_nonneg (sub_nonneg.mpr (cdf_le_one μ x)) _))).symm

/-- For a probability measure $\mu$ on $\mathbb{R}$ with continuous CDF and $k \ge 1$, the
$k$-record transition kernel $K_k = \text{kRecordKernel }\mu\, k$ is a Markov kernel
(Theorem 5.2). -/
theorem isMarkovKernel_kRecordKernel (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) {k : ℕ} (hk : 1 ≤ k) :
    IsMarkovKernel (kRecordKernel μ k) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  by_cases hx : cdf μ x < 1
  · rw [kRecordKernel_apply_measurableSet_of_cdf_lt_one μ k hx MeasurableSet.univ,
      Set.univ_inter, setLIntegral_kRecordKernel_density_eq_ofReal_setIntegral μ k x (Set.Ioi x),
      integral_div, setIntegral_Ioi_one_sub_cdf_pow μ hcont hk x,
      div_self (pow_ne_zero k (sub_pos.mpr hx).ne'), ENNReal.ofReal_one]
  · simp [kRecordKernel_apply, hx]

/-- **Equation (4) (`\label{eq:k-record-kernel}`)** in real-valued form:
for $k \ge 1$, any $x \in \mathbb{R}$ with $F(x) = \text{cdf }\mu(x) < 1$, and any Borel set
$A \in \mathcal{B}(\mathbb{R})$,
$$K_k(x, A) = \int_{A \cap (x, \infty)} \frac{k\,(1 - F(y))^{k-1}}{(1 - F(x))^k}\, dF(y).$$ -/
theorem kRecordKernel_real_apply_of_cdf_lt_one (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : cdf μ x < 1) {A : Set ℝ} (hA : MeasurableSet A) :
    (kRecordKernel μ k x).real A =
      ∫ y in A ∩ Set.Ioi x, (k : ℝ) * (1 - cdf μ y) ^ (k - 1) / (1 - cdf μ x) ^ k ∂μ := by
  have hk_pos : (0 : ℝ) ≤ k := (Nat.cast_pos.mpr hk).le
  rw [measureReal_def, kRecordKernel_apply_measurableSet_of_cdf_lt_one μ k hx hA,
    setLIntegral_kRecordKernel_density_eq_ofReal_setIntegral μ k x (A ∩ Set.Ioi x),
    ENNReal.toReal_ofReal (setIntegral_nonneg (hA.inter measurableSet_Ioi) fun y _ ↦ div_nonneg
      (mul_nonneg hk_pos (pow_nonneg (sub_nonneg.mpr (cdf_le_one μ y)) _))
      (pow_nonneg (sub_pos.mpr hx).le _))]

/-- **Theorem 5.2 (`\label{thm:k-record-kernel}`) proof identity** (lines 842–859):
for $x \in \mathbb{R}$ with $F(x) < 1$, $k \ge 1$, and any Borel set $A \subseteq \mathbb{R}$,
$$Q_k(x, A \cap (x, \infty)) = \text{ENNReal.ofReal }(1 - F(x)) \cdot K_k(x, A).$$ -/
theorem runningOrderStatKernel_inter_Ioi_eq_mul_kRecordKernel (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : cdf μ x < 1)
    {A : Set ℝ} (hA : MeasurableSet A) :
    runningOrderStatKernel μ k x (A ∩ Set.Ioi x) =
      ENNReal.ofReal (1 - cdf μ x) * kRecordKernel μ k x A := by
  have hnot : x ∉ A ∩ Set.Ioi x := fun h ↦ lt_irrefl x h.2
  have hpos : 0 < 1 - cdf μ x := sub_pos.mpr hx
  rw [runningOrderStatKernel_apply_measurableSet μ k x (hA.inter measurableSet_Ioi),
    Measure.dirac_apply' x (hA.inter measurableSet_Ioi), Set.indicator_of_notMem hnot,
    mul_zero, zero_add, Set.inter_assoc, Set.inter_self,
    kRecordKernel_apply_measurableSet_of_cdf_lt_one μ k hx hA,
    setLIntegral_kernel_density_eq_ofReal_setIntegral μ k x (A ∩ Set.Ioi x),
    setLIntegral_kRecordKernel_density_eq_ofReal_setIntegral μ k x (A ∩ Set.Ioi x),
    ← ENNReal.ofReal_mul hpos.le, integral_div, integral_div,
    show (1 - cdf μ x) ^ k = (1 - cdf μ x) ^ (k - 1) * (1 - cdf μ x) by
      rw [← pow_succ, Nat.sub_add_cancel hk],
    ← div_div, mul_div_cancel₀ _ hpos.ne']

/-- **Theorem 5.2 (`\label{thm:k-record-kernel}`) quotient formula** (lines 853–859):
for $F(x) < 1$, $k \ge 1$, and any Borel set $A \subseteq (x, \infty)$,
$$K_k(x, A) = \frac{Q_k(x, A)}{1 - F(x)}.$$ -/
theorem kRecordKernel_real_eq_runningOrderStatKernel_div (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : cdf μ x < 1)
    {A : Set ℝ} (hA : MeasurableSet A) (hA_sub : A ⊆ Set.Ioi x) :
    (kRecordKernel μ k x).real A =
      (runningOrderStatKernel μ k x).real A / (1 - cdf μ x) := by
  have hmul := runningOrderStatKernel_inter_Ioi_eq_mul_kRecordKernel μ hk hx hA
  rw [Set.inter_eq_left.mpr hA_sub] at hmul
  have hpos : 0 < 1 - cdf μ x := sub_pos.mpr hx
  rw [measureReal_def (runningOrderStatKernel μ k x), hmul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hpos.le, ← measureReal_def, mul_div_cancel_left₀ _ hpos.ne']

/-- **Application of Lemma 5.1 to $(U_n)$ (Theorem 5.2 proof, lines 842–859)**:
For the Markov chain with transition kernel $Q_k = \text{runningOrderStatKernel }\mu\, k$ started
at $x$ with $F(x) < 1$, the first hitting value above $x$ has distribution $K_k(x, \cdot)$ on
$(x, \infty)$: for every Borel set $A \subseteq (x, \infty)$,
$$\mathbb{P}_x(U_{\tau_x} \in A) = \frac{Q_k(x, A)}{1 - F(x)} = K_k(x, A).$$ -/
theorem markovChainLaw_dirac_hittingValue_runningOrderStatKernel (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hcont : Continuous (cdf μ)) {k : ℕ} (hk : 1 ≤ k)
    {x : ℝ} (hx : cdf μ x < 1) {A : Set ℝ} (hA : MeasurableSet A) (hA_sub : A ⊆ Set.Ioi x) :
    have : IsMarkovKernel (runningOrderStatKernel μ k) :=
      isMarkovKernel_runningOrderStatKernel μ hcont hk
    (TauCeti.Probability.markovChainLaw (Measure.dirac x) (runningOrderStatKernel μ k)).real
        {w : ℕ → ℝ | w (pathFirstHittingTimeAbove x w) ∈ A} =
      (kRecordKernel μ k x).real A := by
  intro
  have hsupp : (runningOrderStatKernel μ k x).real {x} +
      (runningOrderStatKernel μ k x).real (Set.Ioi x) = 1 := by
    rw [runningOrderStatKernel_singleton_self, runningOrderStatKernel_Ioi_self μ hcont hk hx,
      add_sub_cancel]
  have hpos : 0 < (runningOrderStatKernel μ k x).real (Set.Ioi x) := by
    rw [runningOrderStatKernel_Ioi_self μ hcont hk hx]; exact sub_pos.mpr hx
  rw [markovChainLaw_dirac_real_hittingValue_mem (runningOrderStatKernel μ k) hsupp hpos hA hA_sub,
    runningOrderStatKernel_Ioi_self μ hcont hk hx,
    ← kRecordKernel_real_eq_runningOrderStatKernel_div μ hk hx hA hA_sub]

/-- **Remark 5.5 (`\label{rem:connection-literature}`)**:
For $x < y$ with $F(x) < 1$ and $k \ge 1$, the tail probability of $K_k(x, \cdot)$ is
$$K_k(x, (y, \infty)) = \frac{(1 - F(y))^k}{(1 - F(x))^k}
  = \frac{1 - F_{1:k}(y)}{1 - F_{1:k}(x)}.$$ -/
theorem kRecordKernel_Ioi_of_lt (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) {k : ℕ} (hk : 1 ≤ k) {x y : ℝ}
    (hx : cdf μ x < 1) (hxy : x < y) :
    (kRecordKernel μ k x).real (Set.Ioi y) = (1 - cdf μ y) ^ k / (1 - cdf μ x) ^ k ∧
    (kRecordKernel μ k x).real (Set.Ioi y) =
      (1 - transformedRecordCdf (cdf μ) k y) / (1 - transformedRecordCdf (cdf μ) k x) := by
  have h1 : (kRecordKernel μ k x).real (Set.Ioi y) = (1 - cdf μ y) ^ k / (1 - cdf μ x) ^ k := by
    rw [kRecordKernel_real_apply_of_cdf_lt_one μ hk hx measurableSet_Ioi,
      Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi hxy.le),
      integral_div, setIntegral_Ioi_one_sub_cdf_pow μ hcont hk y]
  exact ⟨h1, by rw [h1, one_sub_transformedRecordCdf, one_sub_transformedRecordCdf]⟩

/-! ### 3. Natural-Filtration Disintegration at Record Times $\mu_n^{(k)}$ and Theorem 5.2 -/

private lemma measure_inter_runningOrderStatSigma_pair_add_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    (hcont : Continuous (cdf (P.map (X 0)))) {k N : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N)
    {E : Set Ω} (hE : MeasurableSet[runningOrderStatSigma X k N] E)
    {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    P (E ∩ {ω | (runningKthOrderStat X k N ω, runningKthOrderStat X k (N + 1) ω) ∈ S}) =
      ∫⁻ ω in E, runningOrderStatKernel (P.map (X 0)) k
        (runningKthOrderStat X k N ω) {y | (runningKthOrderStat X k N ω, y) ∈ S} ∂P := by
  let μ : Measure ℝ := P.map (X 0)
  let _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (hmeas 0).aemeasurable).mpr inferInstance
  let _ : IsMarkovKernel (runningOrderStatKernel μ k) :=
    isMarkovKernel_runningOrderStatKernel μ hcont hk
  obtain ⟨H, hH, rfl⟩ := hE
  obtain ⟨m, rfl⟩ : ∃ m, N = k + m := ⟨N - k, (Nat.add_sub_of_le hkN).symm⟩
  let hist : Ω → Fin (m + 1) → ℝ := fun ω i ↦ runningKthOrderStat X k (k + i.1) ω
  have hhist_meas : Measurable hist :=
    measurable_pi_iff.mpr fun i ↦ measurable_runningKthOrderStat hmeas k (k + i.1)
  let castH : (Fin (m + 1) → ℝ) → (Fin (k + m - k + 1) → ℝ) := fun w i ↦ w ⟨i.1, by omega⟩
  have hcastH : Measurable castH := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  let H' : Set (Fin (m + 1) → ℝ) := castH ⁻¹' H
  have hH' : MeasurableSet H' := hH.preimage hcastH
  have hE_eq : (fun ω (i : Fin (k + m - k + 1)) ↦ runningKthOrderStat X k (k + i.1) ω) ⁻¹' H =
      hist ⁻¹' H' := rfl
  have hlast (ω : Ω) : hist ω (Fin.last m) = runningKthOrderStat X k (k + m) ω := rfl
  let D : Set ((Fin (m + 1) → ℝ) × ℝ) := {p | p.1 ∈ H' ∧ (p.1 (Fin.last m), p.2) ∈ S}
  have hD : MeasurableSet D :=
    (hH'.preimage measurable_fst).inter
      (hS.preimage (((measurable_pi_apply (Fin.last m)).comp measurable_fst).prodMk measurable_snd))
  have hpreD : (fun ω ↦ (hist ω, runningKthOrderStat X k (k + (m + 1)) ω)) ⁻¹' D =
      (hist ⁻¹' H') ∩
        {ω | (runningKthOrderStat X k (k + m) ω, runningKthOrderStat X k (k + m + 1) ω) ∈ S} := by
    ext ω
    simp only [D, Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, hlast, Nat.add_assoc]
  have hpair_meas : Measurable (fun ω ↦ (hist ω, runningKthOrderStat X k (k + (m + 1)) ω)) :=
    hhist_meas.prodMk (measurable_runningKthOrderStat hmeas k (k + (m + 1)))
  have hcp := hasLaw_runningKthOrderStat_markovChainLaw hindep hident hmeas hcont hk
  have hstep := ((TauCeti.Probability.hasLaw_markovChainLaw_iff
    (P.map (runningKthOrderStat X k k)) (runningOrderStatKernel μ k)
    (fun r ↦ (measurable_runningKthOrderStat hmeas k (k + r)).aemeasurable)).mp hcp).2 m
  rw [hE_eq, ← hpreD, ← Measure.map_apply hpair_meas hD]
  change (P.map (fun ω ↦ ((fun i : Fin (m + 1) ↦ runningKthOrderStat X k (k + i.1) ω),
    runningKthOrderStat X k (k + (m + 1)) ω))) D = _
  rw [hstep, Measure.compProd_apply hD,
    TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def]
  have hind : (fun w : Fin (m + 1) → ℝ ↦
      ((runningOrderStatKernel μ k).comap (fun w : Fin (m + 1) → ℝ ↦ w (Fin.last m))
        (measurable_pi_apply (Fin.last m))) w (Prod.mk w ⁻¹' D)) =
      H'.indicator (fun w ↦ runningOrderStatKernel μ k (w (Fin.last m))
        {y | (w (Fin.last m), y) ∈ S}) := by
    funext w
    rw [Kernel.comap_apply]
    by_cases hw : w ∈ H'
    · rw [Set.indicator_of_mem hw,
        show Prod.mk w ⁻¹' D = {y | (w (Fin.last m), y) ∈ S} by ext y; simp [D, hw]]
    · rw [Set.indicator_of_notMem hw, show Prod.mk w ⁻¹' D = ∅ by ext y; simp [D, hw],
        measure_empty]
  have hslice_meas : Measurable (fun x : ℝ ↦ runningOrderStatKernel μ k x {y | (x, y) ∈ S}) :=
    Kernel.measurable_kernel_prodMk_left hS
  change ∫⁻ w, ((runningOrderStatKernel μ k).comap (fun w : Fin (m + 1) → ℝ ↦ w (Fin.last m))
      (measurable_pi_apply (Fin.last m))) w (Prod.mk w ⁻¹' D) ∂(P.map hist) = _
  rw [hind, lintegral_indicator hH']
  exact setLIntegral_map hH' (hslice_meas.comp (measurable_pi_apply (Fin.last m))) hhist_meas

private lemma measure_inter_runningOrderStatSigma_stay
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    (hcont : Continuous (cdf (P.map (X 0)))) {k N : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N)
    {E : Set Ω} (hE : MeasurableSet[runningOrderStatSigma X k N] E) :
    P (E ∩ {ω | runningKthOrderStat X k (N + 1) ω ≤ runningKthOrderStat X k N ω}) =
      ∫⁻ ω in E, ENNReal.ofReal (cdf (P.map (X 0)) (runningKthOrderStat X k N ω)) ∂P := by
  let S : Set (ℝ × ℝ) := {p | p.2 ≤ p.1}
  have hS : MeasurableSet S := measurableSet_le measurable_snd measurable_fst
  have h1 := measure_inter_runningOrderStatSigma_pair_add_one hindep hident hmeas hcont hk hkN hE hS
  refine h1.trans (setLIntegral_congr_fun (runningOrderStatSigma_le hmeas k N E hE) fun ω _ ↦ ?_)
  have hsec : {y : ℝ | (runningKthOrderStat X k N ω, y) ∈ S} =
      Set.Iic (runningKthOrderStat X k N ω) := rfl
  have hemp : Set.Iic (runningKthOrderStat X k N ω) ∩ Set.Ioi (runningKthOrderStat X k N ω) = ∅ :=
    Set.Iic_inter_Ioi.trans (Set.Ioc_self _)
  rw [hsec, runningOrderStatKernel_apply_measurableSet _ k _ measurableSet_Iic,
    Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_of_mem (Set.mem_Iic.mpr le_rfl),
    Pi.one_apply, mul_one, hemp, Measure.restrict_empty, lintegral_zero_measure, add_zero]

private lemma measure_inter_runningOrderStatSigma_jump
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    (hcont : Continuous (cdf (P.map (X 0)))) {k N : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N)
    {E : Set Ω} (hE : MeasurableSet[runningOrderStatSigma X k N] E)
    {C : Set ℝ} (hC : MeasurableSet C) :
    P (E ∩ {ω | runningKthOrderStat X k N ω < runningKthOrderStat X k (N + 1) ω ∧
        runningKthOrderStat X k (N + 1) ω ∈ C}) =
      ∫⁻ ω in E, ENNReal.ofReal (1 - cdf (P.map (X 0)) (runningKthOrderStat X k N ω)) *
        kRecordKernel (P.map (X 0)) k (runningKthOrderStat X k N ω) C ∂P := by
  let μ : Measure ℝ := P.map (X 0)
  let _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (hmeas 0).aemeasurable).mpr inferInstance
  let S : Set (ℝ × ℝ) := {p | p.1 < p.2 ∧ p.2 ∈ C}
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_fst measurable_snd).inter (hC.preimage measurable_snd)
  have h1 := measure_inter_runningOrderStatSigma_pair_add_one hindep hident hmeas hcont hk hkN hE hS
  refine h1.trans (setLIntegral_congr_fun_ae (runningOrderStatSigma_le hmeas k N E hE) ?_)
  filter_upwards [ae_forall_cdf_obs_lt_one_of_continuous_cdf hident hmeas hcont] with ω hcdf _
  have hlt1 : cdf μ (runningKthOrderStat X k N ω) < 1 := by
    rw [runningKthOrderStat_eq_orderStatistic X hk hkN ω, TauCeti.orderStatistic_def]
    exact hcdf (Tuple.sort (fun j : Fin N ↦ X j ω) ⟨N - k, by omega⟩).1
  rw [show {y : ℝ | (runningKthOrderStat X k N ω, y) ∈ S} =
      C ∩ Set.Ioi (runningKthOrderStat X k N ω) by ext y; simp [S, and_comm]]
  exact runningOrderStatKernel_inter_Ioi_eq_mul_kRecordKernel μ hk hlt1 hC

private lemma measurable_runningOrderStatSigma_self {Ω : Type*} (X : ℕ → Ω → ℝ)
    {k m r : ℕ} (hkm : k ≤ m) (hmr : m ≤ r) :
    Measurable[runningOrderStatSigma X k r] (runningKthOrderStat X k m) := by
  have hcomp : runningKthOrderStat X k m =
      (fun w : Fin (r - k + 1) → ℝ ↦ w ⟨m - k, by omega⟩) ∘
        (fun ω (i : Fin (r - k + 1)) ↦ runningKthOrderStat X k (k + i.1) ω) := by
    funext ω; dsimp; rw [Nat.add_sub_of_le hkm]
  rw [hcomp]
  exact (measurable_pi_apply _).comp (comap_measurable _)

private lemma setLIntegral_runningOrderStatSigma_stay_steps
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    (hcont : Continuous (cdf (P.map (X 0)))) {k r : ℕ} (hk : 1 ≤ k) (hkr : k ≤ r)
    (d : ℕ) {E₀ : Set Ω} (hE₀ : MeasurableSet[runningOrderStatSigma X k r] E₀)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω in E₀ ∩ {ω | runningKthOrderStat X k (r + d) ω ≤ runningKthOrderStat X k r ω},
        g (runningKthOrderStat X k r ω) ∂P =
      ∫⁻ ω in E₀, (ENNReal.ofReal (cdf (P.map (X 0)) (runningKthOrderStat X k r ω))) ^ d *
        g (runningKthOrderStat X k r ω) ∂P := by
  let μ : Measure ℝ := P.map (X 0)
  have hUr_meas : Measurable (runningKthOrderStat X k r) := measurable_runningKthOrderStat hmeas k r
  have hUr_G : Measurable[runningOrderStatSigma X k r] (runningKthOrderStat X k r) :=
    measurable_runningOrderStatSigma_self X hkr le_rfl
  have hset_eq : ∀ d : ℕ, ∀ {A : Set ℝ}, MeasurableSet A →
      P (E₀ ∩ (runningKthOrderStat X k r ⁻¹' A) ∩
          {ω | runningKthOrderStat X k (r + d) ω ≤ runningKthOrderStat X k r ω}) =
        ∫⁻ ω in E₀ ∩ (runningKthOrderStat X k r ⁻¹' A),
          (ENNReal.ofReal (cdf μ (runningKthOrderStat X k r ω))) ^ d ∂P := by
    intro d
    induction d with
    | zero =>
      intro A _
      rw [show {ω : Ω | runningKthOrderStat X k (r + 0) ω ≤ runningKthOrderStat X k r ω} =
        Set.univ by ext ω; simp, Set.inter_univ]
      simp
    | succ d ih =>
      intro A hA
      let Ed : Set Ω := E₀ ∩ (runningKthOrderStat X k r ⁻¹' A) ∩
        {ω | runningKthOrderStat X k (r + d) ω ≤ runningKthOrderStat X k r ω}
      have hEd_G : MeasurableSet[runningOrderStatSigma X k (r + d)] Ed :=
        (runningOrderStatSigma_mono X k hkr (Nat.le_add_right r d) _
          (hE₀.inter (hUr_G hA))).inter
          (@measurableSet_le _ _ _ _ _ (runningOrderStatSigma X k (r + d)) _ _ _ _ _
            (measurable_runningOrderStatSigma_self X (by omega) le_rfl)
            (measurable_runningOrderStatSigma_self X hkr (Nat.le_add_right r d)))
      have hEd_amb : MeasurableSet Ed := runningOrderStatSigma_le hmeas k (r + d) Ed hEd_G
      have hstep_set :
          E₀ ∩ (runningKthOrderStat X k r ⁻¹' A) ∩
              {ω | runningKthOrderStat X k (r + (d + 1)) ω ≤ runningKthOrderStat X k r ω} =
            Ed ∩ {ω | runningKthOrderStat X k (r + d + 1) ω ≤
              runningKthOrderStat X k (r + d) ω} := by
        ext ω
        simp only [Ed, Set.mem_inter_iff, Set.mem_ofPred_eq, ← Nat.add_assoc]
        refine ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, (runningKthOrderStat_le_add_one X hk (by omega) ω).trans h2⟩,
            h2.trans (runningKthOrderStat_mono X hk hkr (Nat.le_add_right r d) ω)⟩,
          fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h3.trans h2⟩⟩
      rw [hstep_set,
        measure_inter_runningOrderStatSigma_stay hindep hident hmeas hcont hk (by omega) hEd_G]
      have hcongr :
          ∫⁻ ω in Ed, ENNReal.ofReal (cdf μ (runningKthOrderStat X k (r + d) ω)) ∂P =
            ∫⁻ ω in Ed, ENNReal.ofReal (cdf μ (runningKthOrderStat X k r ω)) ∂P :=
        setLIntegral_congr_fun hEd_amb fun ω hω ↦ by
          rw [le_antisymm hω.2 (runningKthOrderStat_mono X hk hkr (Nat.le_add_right r d) ω)]
      rw [hcongr]
      have hfcdf : Measurable (fun x : ℝ ↦ ENNReal.ofReal (cdf μ x)) :=
        (monotone_cdf μ).measurable.ennreal_ofReal
      have hν_eq : (P.restrict Ed).map (runningKthOrderStat X k r) =
          ((P.restrict (E₀ ∩ (runningKthOrderStat X k r ⁻¹' A))).map
            (runningKthOrderStat X k r)).withDensity
            (fun x ↦ (ENNReal.ofReal (cdf μ x)) ^ d) := by
        ext B hB
        have hEA_B : E₀ ∩ (runningKthOrderStat X k r ⁻¹' (A ∩ B)) =
            E₀ ∩ (runningKthOrderStat X k r ⁻¹' A) ∩ (runningKthOrderStat X k r ⁻¹' B) := by
          ext ω; simp [Set.inter_assoc]
        have hEd_B : Ed ∩ (runningKthOrderStat X k r ⁻¹' B) =
            E₀ ∩ (runningKthOrderStat X k r ⁻¹' (A ∩ B)) ∩
              {ω | runningKthOrderStat X k (r + d) ω ≤ runningKthOrderStat X k r ω} := by
          ext ω; simp only [Ed, Set.mem_inter_iff, Set.mem_preimage]; tauto
        rw [Measure.map_apply hUr_meas hB, Measure.restrict_apply (hB.preimage hUr_meas),
          Set.inter_comm _ Ed, hEd_B, ih (hA.inter hB), withDensity_apply _ hB,
          setLIntegral_map hB (hfcdf.pow_const d) hUr_meas,
          Measure.restrict_restrict (hB.preimage hUr_meas),
          Set.inter_comm (runningKthOrderStat X k r ⁻¹' B), ← hEA_B]
      rw [← lintegral_map hfcdf hUr_meas (μ := P.restrict Ed), hν_eq,
        lintegral_withDensity_eq_lintegral_mul _ (hfcdf.pow_const d) hfcdf,
        lintegral_map ((hfcdf.pow_const d).mul hfcdf) hUr_meas]
      exact lintegral_congr fun _ ↦ by dsimp; rw [pow_succ]
  have hfcdf_d : Measurable (fun x : ℝ ↦ (ENNReal.ofReal (cdf μ x)) ^ d) :=
    ((monotone_cdf μ).measurable.ennreal_ofReal).pow_const d
  have hν_eq :
      (P.restrict (E₀ ∩ {ω | runningKthOrderStat X k (r + d) ω ≤ runningKthOrderStat X k r ω})).map
          (runningKthOrderStat X k r) =
        ((P.restrict E₀).map (runningKthOrderStat X k r)).withDensity
          (fun x ↦ (ENNReal.ofReal (cdf μ x)) ^ d) := by
    ext A hA
    have hpre :
        (runningKthOrderStat X k r ⁻¹' A) ∩
            (E₀ ∩ {ω | runningKthOrderStat X k (r + d) ω ≤ runningKthOrderStat X k r ω}) =
          E₀ ∩ (runningKthOrderStat X k r ⁻¹' A) ∩
            {ω | runningKthOrderStat X k (r + d) ω ≤ runningKthOrderStat X k r ω} := by
      ext ω; simp only [Set.mem_inter_iff]; tauto
    rw [Measure.map_apply hUr_meas hA, Measure.restrict_apply (hA.preimage hUr_meas), hpre,
      hset_eq d hA, withDensity_apply _ hA, setLIntegral_map hA hfcdf_d hUr_meas,
      Measure.restrict_restrict (hA.preimage hUr_meas),
      Set.inter_comm (runningKthOrderStat X k r ⁻¹' A)]
  rw [← lintegral_map hg hUr_meas, hν_eq,
    lintegral_withDensity_eq_lintegral_mul _ hfcdf_d hg,
    lintegral_map (hfcdf_d.mul hg) hUr_meas]
  rfl

private lemma measure_inter_runningOrderStatSigma_stay_and_jump
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    (hcont : Continuous (cdf (P.map (X 0)))) {k r : ℕ} (hk : 1 ≤ k) (hkr : k ≤ r)
    (d : ℕ) {E₀ : Set Ω} (hE₀ : MeasurableSet[runningOrderStatSigma X k r] E₀)
    {C : Set ℝ} (hC : MeasurableSet C) :
    P (E₀ ∩ {ω | runningKthOrderStat X k (r + d) ω ≤ runningKthOrderStat X k r ω ∧
        runningKthOrderStat X k r ω < runningKthOrderStat X k (r + d + 1) ω ∧
        runningKthOrderStat X k (r + d + 1) ω ∈ C}) =
      ∫⁻ ω in E₀,
        (ENNReal.ofReal (cdf (P.map (X 0)) (runningKthOrderStat X k r ω))) ^ d *
          (ENNReal.ofReal (1 - cdf (P.map (X 0)) (runningKthOrderStat X k r ω)) *
            kRecordKernel (P.map (X 0)) k (runningKthOrderStat X k r ω) C) ∂P := by
  let μ : Measure ℝ := P.map (X 0)
  let Ed : Set Ω := E₀ ∩ {ω | runningKthOrderStat X k (r + d) ω ≤ runningKthOrderStat X k r ω}
  have hEd_G : MeasurableSet[runningOrderStatSigma X k (r + d)] Ed :=
    (runningOrderStatSigma_mono X k hkr (Nat.le_add_right r d) _ hE₀).inter
      (@measurableSet_le _ _ _ _ _ (runningOrderStatSigma X k (r + d)) _ _ _ _ _
        (measurable_runningOrderStatSigma_self X (by omega) le_rfl)
        (measurable_runningOrderStatSigma_self X hkr (Nat.le_add_right r d)))
  have hEd_amb : MeasurableSet Ed := runningOrderStatSigma_le hmeas k (r + d) Ed hEd_G
  have hset_eq :
      E₀ ∩ {ω | runningKthOrderStat X k (r + d) ω ≤ runningKthOrderStat X k r ω ∧
          runningKthOrderStat X k r ω < runningKthOrderStat X k (r + d + 1) ω ∧
          runningKthOrderStat X k (r + d + 1) ω ∈ C} =
        Ed ∩ {ω | runningKthOrderStat X k (r + d) ω < runningKthOrderStat X k (r + d + 1) ω ∧
          runningKthOrderStat X k (r + d + 1) ω ∈ C} := by
    ext ω
    simp only [Ed, Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, h2⟩, ?_, h4⟩,
      fun ⟨⟨h1, h2⟩, h3, h4⟩ ↦ ⟨h1, h2, ?_, h4⟩⟩ <;>
    · have heq_ω : runningKthOrderStat X k (r + d) ω = runningKthOrderStat X k r ω :=
        le_antisymm h2 (runningKthOrderStat_mono X hk hkr (Nat.le_add_right r d) ω)
      exact heq_ω ▸ h3
  let g : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (1 - cdf μ x) * kRecordKernel μ k x C
  have hg : Measurable g :=
    ((measurable_const.sub (monotone_cdf μ).measurable).ennreal_ofReal).mul
      ((kRecordKernel μ k).measurable_coe hC)
  rw [hset_eq,
    measure_inter_runningOrderStatSigma_jump hindep hident hmeas hcont hk (by omega) hEd_G hC]
  have hcongr :
      ∫⁻ ω in Ed, g (runningKthOrderStat X k (r + d) ω) ∂P =
        ∫⁻ ω in Ed, g (runningKthOrderStat X k r ω) ∂P :=
    setLIntegral_congr_fun hEd_amb fun ω hω ↦ by
      rw [le_antisymm hω.2 (runningKthOrderStat_mono X hk hkr (Nat.le_add_right r d) ω)]
  change ∫⁻ ω in Ed, g (runningKthOrderStat X k (r + d) ω) ∂P = _
  rw [hcongr, setLIntegral_runningOrderStatSigma_stay_steps hindep hident hmeas hcont hk hkr d
    hE₀ hg]

/-- Monotonicity characterization of the next ordinary record time $\mu_{n+1}^{(k)}$:
when $\mu_n^{(k)}(\omega) = r \ge k$, one has $\mu_{n+1}^{(k)}(\omega) = r + d + 1$
($d \in \mathbb{N}$) if and only if $U_{r+d}(\omega) \le U_r(\omega)$ and
$U_r(\omega) < U_{r+d+1}(\omega)$. -/
theorem ordRecordTimeUn_add_one_eq_add_iff {Ω : Type*} (X : ℕ → Ω → ℝ)
    {k n r : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hkr : k ≤ r) (d : ℕ) {ω : Ω}
    (hr : ordRecordTimeUn X k n ω = r) :
    ordRecordTimeUn X k (n + 1) ω = r + d + 1 ↔
      runningKthOrderStat X k (r + d) ω ≤ runningKthOrderStat X k r ω ∧
        runningKthOrderStat X k r ω < runningKthOrderStat X k (r + d + 1) ω := by
  rw [ordRecordTimeUn_add_one X k hn ω, hr]
  let S : Set ℕ := {j : ℕ | r < j ∧ runningKthOrderStat X k r ω < runningKthOrderStat X k j ω}
  change sInf S = r + d + 1 ↔ _
  constructor
  · intro hsInf
    have hmem : r + d + 1 ∈ S := by
      rw [← hsInf]
      refine Nat.sInf_mem ?_
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Nat.sInf_empty] at hsInf
      omega
    refine ⟨?_, hmem.2⟩
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · have hnot : r + d ∉ S :=
        Nat.notMem_of_lt_sInf (by simpa only [hsInf] using Nat.lt_succ_self (r + d))
      simp only [S, Set.mem_ofPred_eq, not_and, not_lt] at hnot
      exact hnot (Nat.lt_add_of_pos_right hd)
  · rintro ⟨hle, hgt⟩
    have hmem : r + d + 1 ∈ S := ⟨by omega, hgt⟩
    apply le_antisymm (Nat.sInf_le hmem)
    have hsInf_mem : sInf S ∈ S := Nat.sInf_mem ⟨r + d + 1, hmem⟩
    have hr_lt : r < sInf S := hsInf_mem.1
    by_contra hlt
    push Not at hlt
    have hmono := runningKthOrderStat_mono X hk (by omega : k ≤ sInf S) (Nat.le_of_lt_succ hlt) ω
    exact not_le_of_gt hsInf_mem.2 (hmono.trans hle)

private def IsOrdRecTimeAt {Ω : Type*} (X : ℕ → Ω → ℝ) (k : ℕ) : ℕ → ℕ → Ω → Prop
  | 0, r, _ => r = 0
  | 1, r, _ => r = k
  | n + 2, r, ω =>
      ∃ r₀ ∈ Finset.Ico k r,
        IsOrdRecTimeAt X k (n + 1) r₀ ω ∧
          runningKthOrderStat X k (r - 1) ω ≤ runningKthOrderStat X k r₀ ω ∧
          runningKthOrderStat X k r₀ ω < runningKthOrderStat X k r ω

private noncomputable def ordRecPrefixAt {Ω : Type*} (X : ℕ → Ω → ℝ) (k : ℕ) :
    (m : ℕ) → ℕ → Ω → (Fin (m + 1) → ℝ)
  | 0, _, ω => fun _ ↦ runningKthOrderStat X k k ω
  | m + 1, r, ω =>
      Fin.snoc
        (∑ r₀ ∈ Finset.Ico k r,
          {ω' : Ω | IsOrdRecTimeAt X k (m + 1) r₀ ω'}.indicator (ordRecPrefixAt X k m r₀) ω)
        (runningKthOrderStat X k r ω)

private lemma measurableSet_runningOrderStatSigma_isOrdRecTimeAt {Ω : Type*}
    (X : ℕ → Ω → ℝ) (k : ℕ) :
    ∀ (m r : ℕ), k ≤ r →
      MeasurableSet[runningOrderStatSigma X k r] {ω | IsOrdRecTimeAt X k (m + 1) r ω}
  | 0, r, _ => MeasurableSet.const (r = k)
  | m + 1, r, hkr => by
    have heq : {ω | IsOrdRecTimeAt X k (m + 2) r ω} =
        ⋃ r₀ ∈ Finset.Ico k r,
          ({ω | IsOrdRecTimeAt X k (m + 1) r₀ ω} ∩
            {ω | runningKthOrderStat X k (r - 1) ω ≤ runningKthOrderStat X k r₀ ω}) ∩
            {ω | runningKthOrderStat X k r₀ ω < runningKthOrderStat X k r ω} := by
      ext ω
      simp only [IsOrdRecTimeAt, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun ⟨r₀, h1, h2, h3, h4⟩ ↦ ⟨r₀, h1, ⟨h2, h3⟩, h4⟩,
        fun ⟨r₀, h1, ⟨h2, h3⟩, h4⟩ ↦ ⟨r₀, h1, h2, h3, h4⟩⟩
    rw [heq]
    refine Finset.measurableSet_biUnion _ fun r₀ hr₀ ↦ ?_
    have hr₀_ge : k ≤ r₀ := (Finset.mem_Ico.mp hr₀).1
    have hr₀_lt : r₀ < r := (Finset.mem_Ico.mp hr₀).2
    have h1 : MeasurableSet[runningOrderStatSigma X k r]
        {ω | IsOrdRecTimeAt X k (m + 1) r₀ ω} :=
      runningOrderStatSigma_mono X k hr₀_ge hr₀_lt.le _
        (measurableSet_runningOrderStatSigma_isOrdRecTimeAt X k m r₀ hr₀_ge)
    have h2 : MeasurableSet[runningOrderStatSigma X k r]
        {ω | runningKthOrderStat X k (r - 1) ω ≤ runningKthOrderStat X k r₀ ω} :=
      @measurableSet_le _ _ _ _ _ (runningOrderStatSigma X k r) _ _ _ _ _
        (measurable_runningOrderStatSigma_self X (by omega) (by omega))
        (measurable_runningOrderStatSigma_self X hr₀_ge hr₀_lt.le)
    have h3 : MeasurableSet[runningOrderStatSigma X k r]
        {ω | runningKthOrderStat X k r₀ ω < runningKthOrderStat X k r ω} :=
      @measurableSet_lt _ _ _ _ _ (runningOrderStatSigma X k r) _ _ _ _ _
        (measurable_runningOrderStatSigma_self X hr₀_ge hr₀_lt.le)
        (measurable_runningOrderStatSigma_self X hkr le_rfl)
    exact (h1.inter h2).inter h3

private lemma measurable_runningOrderStatSigma_ordRecPrefixAt {Ω : Type*}
    (X : ℕ → Ω → ℝ) (k : ℕ) :
    ∀ (m r : ℕ), k ≤ r →
      Measurable[runningOrderStatSigma X k r] (ordRecPrefixAt X k m r)
  | 0, r, hkr =>
    @measurable_pi_iff Ω (Fin 1) (fun _ ↦ ℝ) (runningOrderStatSigma X k r) _ _ |>.mpr
      fun _ ↦ measurable_runningOrderStatSigma_self X le_rfl hkr
  | m + 1, r, hkr => by
    refine @measurable_pi_iff Ω (Fin (m + 2)) (fun _ ↦ ℝ) (runningOrderStatSigma X k r) _ _ |>.mpr
      fun i ↦ ?_
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [show (fun ω ↦ ordRecPrefixAt X k (m + 1) r ω (Fin.last (m + 1))) =
        runningKthOrderStat X k r by funext ω; simp [ordRecPrefixAt]]
      exact measurable_runningOrderStatSigma_self X hkr le_rfl
    · have hcast : (fun ω ↦ ordRecPrefixAt X k (m + 1) r ω j.castSucc) =
          fun ω ↦ ∑ r₀ ∈ Finset.Ico k r,
            {ω' : Ω | IsOrdRecTimeAt X k (m + 1) r₀ ω'}.indicator
              (fun ω' ↦ ordRecPrefixAt X k m r₀ ω' j) ω := by
        funext ω
        dsimp [ordRecPrefixAt]
        rw [Fin.snoc_castSucc, Finset.sum_apply]
        refine Finset.sum_congr rfl fun r₀ _ ↦ ?_
        by_cases h : IsOrdRecTimeAt X k (m + 1) r₀ ω <;> simp [h]
      rw [hcast]
      refine @Finset.measurable_sum _ _ _ _ _ _ (runningOrderStatSigma X k r) _ _ fun r₀ hr₀ ↦ ?_
      have hr₀_ge : k ≤ r₀ := (Finset.mem_Ico.mp hr₀).1
      have hr₀_lt : r₀ < r := (Finset.mem_Ico.mp hr₀).2
      have hset : MeasurableSet[runningOrderStatSigma X k r]
          {ω' : Ω | IsOrdRecTimeAt X k (m + 1) r₀ ω'} :=
        runningOrderStatSigma_mono X k hr₀_ge hr₀_lt.le _
          (measurableSet_runningOrderStatSigma_isOrdRecTimeAt X k m r₀ hr₀_ge)
      have hfun : Measurable[runningOrderStatSigma X k r]
          (fun ω' ↦ ordRecPrefixAt X k m r₀ ω' j) :=
        ((measurable_pi_apply j).comp
          (measurable_runningOrderStatSigma_ordRecPrefixAt X k m r₀ hr₀_ge)).mono
          (runningOrderStatSigma_mono X k hr₀_ge hr₀_lt.le) le_rfl
      exact hfun.indicator hset

private lemma isOrdRecTimeAt_iff_and_ordRecPrefixAt_eq {Ω : Type*} (X : ℕ → Ω → ℝ)
    {k : ℕ} (hk : 1 ≤ k) {ω : Ω}
    (hU_rec : ∀ m ≥ k, ∃ j > m, runningKthOrderStat X k m ω < runningKthOrderStat X k j ω) :
    ∀ (m : ℕ),
      (∀ r ≥ k, IsOrdRecTimeAt X k (m + 1) r ω ↔ ordRecordTimeUn X k (m + 1) ω = r) ∧
      ordRecPrefixAt X k m (ordRecordTimeUn X k (m + 1) ω) ω =
        fun i : Fin (m + 1) ↦ ordRecordValueUn X k (i.1 + 1) ω
  | 0 => by
    refine ⟨fun r _ ↦ by simp [IsOrdRecTimeAt, eq_comm], ?_⟩
    funext i
    have hi0 : i.1 = 0 := by omega
    rw [hi0, zero_add]
    simp [ordRecPrefixAt]
  | m + 1 => by
    obtain ⟨ih_iff, ih_pref⟩ := isOrdRecTimeAt_iff_and_ordRecPrefixAt_eq X hk hU_rec m
    have hku : k ≤ ordRecordTimeUn X k (m + 1) ω :=
      le_ordRecordTimeUn_of_forall_exists_gt X (Nat.succ_pos m) hU_rec
    have hlt_succ : ordRecordTimeUn X k (m + 1) ω < ordRecordTimeUn X k (m + 2) ω :=
      ordRecordTimeUn_lt_add_one_of_forall_exists_gt X (Nat.succ_pos m) hU_rec
    have hiff_r : ∀ r ≥ k, IsOrdRecTimeAt X k (m + 2) r ω ↔ ordRecordTimeUn X k (m + 2) ω = r := by
      intro r hkr
      dsimp [IsOrdRecTimeAt]
      constructor
      · rintro ⟨r₀, hr₀_mem, hr₀_time, hle, hgt⟩
        have hr₀_ge : k ≤ r₀ := (Finset.mem_Ico.mp hr₀_mem).1
        have hr₀_lt : r₀ < r := (Finset.mem_Ico.mp hr₀_mem).2
        have hr₀_eq : ordRecordTimeUn X k (m + 1) ω = r₀ := (ih_iff r₀ hr₀_ge).mp hr₀_time
        have hrd : r = r₀ + (r - r₀ - 1) + 1 := by omega
        have hrd_sub : r - 1 = r₀ + (r - r₀ - 1) := by omega
        rw [hrd_sub] at hle
        rw [hrd] at hgt ⊢
        exact (ordRecordTimeUn_add_one_eq_add_iff X hk (Nat.succ_pos m) hr₀_ge
          (r - r₀ - 1) hr₀_eq).mpr ⟨hle, hgt⟩
      · intro hr_eq
        let r₀ := ordRecordTimeUn X k (m + 1) ω
        have hr₀_lt : r₀ < r := hr_eq ▸ hlt_succ
        have hrd : r = r₀ + (r - r₀ - 1) + 1 := by omega
        have hrd_sub : r - 1 = r₀ + (r - r₀ - 1) := by omega
        have hr1 : r - 1 + 1 = r := by omega
        have hstep := (ordRecordTimeUn_add_one_eq_add_iff X hk (Nat.succ_pos m) hku
          (r - r₀ - 1) rfl).mp (hrd ▸ hr_eq)
        rw [← hrd_sub] at hstep
        rw [hr1] at hstep
        exact ⟨r₀, Finset.mem_Ico.mpr ⟨hku, hr₀_lt⟩, (ih_iff r₀ hku).mpr rfl, hstep⟩
    refine ⟨hiff_r, ?_⟩
    let r := ordRecordTimeUn X k (m + 2) ω
    let r₀ := ordRecordTimeUn X k (m + 1) ω
    have hr₀_mem : r₀ ∈ Finset.Ico k r := Finset.mem_Ico.mpr ⟨hku, hlt_succ⟩
    have hsum_eq :
        ∑ s ∈ Finset.Ico k r,
            {ω' : Ω | IsOrdRecTimeAt X k (m + 1) s ω'}.indicator
              (ordRecPrefixAt X k m s) ω =
          fun i : Fin (m + 1) ↦ ordRecordValueUn X k (i.1 + 1) ω := by
      rw [Finset.sum_eq_single r₀]
      · rw [Set.indicator_of_mem ((ih_iff r₀ hku).mpr rfl), ih_pref]
      · intro s hs hne
        have hs_ge : k ≤ s := (Finset.mem_Ico.mp hs).1
        have hnot : ¬ IsOrdRecTimeAt X k (m + 1) s ω := by
          rw [ih_iff s hs_ge]
          exact fun h ↦ hne h.symm
        exact Set.indicator_of_notMem hnot _
      · intro hnot
        exact (hnot hr₀_mem).elim
    funext i
    dsimp [ordRecPrefixAt]
    rw [hsum_eq]
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [Fin.snoc_last]; rfl
    · simp

private lemma map_ordRecordValueUn_prefix_succ_eq_compProd
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    (hcont : Continuous (cdf (P.map (X 0)))) {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    have : IsProbabilityMeasure (P.map (X 0)) :=
      (Measure.isProbabilityMeasure_map_iff (hmeas 0).aemeasurable).mpr inferInstance
    have : IsMarkovKernel (kRecordKernel (P.map (X 0)) k) :=
      isMarkovKernel_kRecordKernel (P.map (X 0)) hcont hk
    P.map (fun ω ↦ ((fun i : Fin (m + 1) ↦ ordRecordValueUn X k (i.1 + 1) ω),
        ordRecordValueUn X k (m + 2) ω)) =
      TauCeti.Probability.prefixLaw P (fun r ω ↦ ordRecordValueUn X k (r + 1) ω) (m + 1) ⊗ₘ
        (kRecordKernel (P.map (X 0)) k).comap
          (fun w : Fin (m + 1) → ℝ ↦ w (Fin.last m)) (measurable_pi_apply (Fin.last m)) := by
  intro _ _
  let μ : Measure ℝ := P.map (X 0)
  let Y : ℕ → Ω → ℝ := fun r ω ↦ ordRecordValueUn X k (r + 1) ω
  have hY (r : ℕ) : Measurable (Y r) := measurable_ordRecordValueUn hmeas k (r + 1)
  have hpre : Measurable fun ω (i : Fin (m + 1)) ↦ Y i ω := measurable_pi_iff.mpr fun i ↦ hY i
  refine Measure.ext_prod fun {B C} hB hC ↦ ?_
  rw [Measure.map_apply (hpre.prodMk (hY (m + 1))) (hB.prod hC),
    TauCeti.Probability.prefixLaw_compProd_apply_prod (kRecordKernel μ k) hY m hB hC]
  let E_B : Set Ω := (fun ω (i : Fin (m + 1)) ↦ Y i ω) ⁻¹' B
  change P ((fun ω ↦ ((fun i : Fin (m + 1) ↦ Y i ω), Y (m + 1) ω)) ⁻¹' (B ×ˢ C)) =
    ∫⁻ ω in E_B, kRecordKernel μ k (Y m ω) C ∂P
  let Er : ℕ → Set Ω := fun d ↦
    {ω | IsOrdRecTimeAt X k (m + 1) (k + d) ω ∧ ordRecPrefixAt X k m (k + d) ω ∈ B}
  have hEr_G (d : ℕ) : MeasurableSet[runningOrderStatSigma X k (k + d)] (Er d) :=
    (measurableSet_runningOrderStatSigma_isOrdRecTimeAt X k m (k + d)
      (Nat.le_add_right k d)).inter
      (hB.preimage (measurable_runningOrderStatSigma_ordRecPrefixAt X k m (k + d)
        (Nat.le_add_right k d)))
  have hEr_amb (d : ℕ) : MeasurableSet (Er d) :=
    runningOrderStatSigma_le hmeas k (k + d) (Er d) (hEr_G d)
  let Edj : ℕ → ℕ → Set Ω := fun d j ↦
    Er d ∩ {ω | runningKthOrderStat X k (k + d + j) ω ≤ runningKthOrderStat X k (k + d) ω ∧
      runningKthOrderStat X k (k + d) ω < runningKthOrderStat X k (k + d + j + 1) ω ∧
      runningKthOrderStat X k (k + d + j + 1) ω ∈ C}
  have hEdj_meas (d j : ℕ) : MeasurableSet (Edj d j) :=
    (hEr_amb d).inter
      ((measurableSet_le (measurable_runningKthOrderStat hmeas k (k + d + j))
          (measurable_runningKthOrderStat hmeas k (k + d))).inter
        ((measurableSet_lt (measurable_runningKthOrderStat hmeas k (k + d))
            (measurable_runningKthOrderStat hmeas k (k + d + j + 1))).inter
          (hC.preimage (measurable_runningKthOrderStat hmeas k (k + d + j + 1)))))
  have hdisj_j (d : ℕ) : Pairwise (Disjoint on fun j : ℕ ↦ Edj d j) := fun j₁ j₂ hne ↦
    Set.disjoint_left.mpr fun ω h1 h2 ↦ hne <| by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (not_le_of_gt h1.2.2.1 ((runningKthOrderStat_mono X hk (by omega)
          (show k + d + j₁ + 1 ≤ k + d + j₂ by omega) ω).trans h2.2.1)).elim
      · exact (not_le_of_gt h2.2.2.1 ((runningKthOrderStat_mono X hk (by omega)
          (show k + d + j₂ + 1 ≤ k + d + j₁ by omega) ω).trans h1.2.1)).elim
  have hae_good :=
    (ae_forall_exists_gt_runningKthOrderStat hindep hident hmeas hcont hk).and
      (ae_forall_cdf_obs_lt_one_of_continuous_cdf hident hmeas hcont)
  have hdisj_Er_ae : Pairwise (AEDisjoint P on Er) := fun d₁ d₂ hne ↦ by
    have hae_not : ∀ᵐ ω ∂P, ω ∉ Er d₁ ∩ Er d₂ := by
      filter_upwards [hae_good] with ω ⟨hU_rec, _⟩ ⟨h1, h2⟩
      have hiff := (isOrdRecTimeAt_iff_and_ordRecPrefixAt_eq X hk hU_rec m).1
      exact hne (Nat.add_left_cancel (((hiff (k + d₁) (Nat.le_add_right k d₁)).mp h1.1).symm.trans
        ((hiff (k + d₂) (Nat.le_add_right k d₂)).mp h2.1)))
    simpa only [Function.onFun, AEDisjoint, Classical.not_not, Set.ofPred_mem_eq] using
      ae_iff.mp hae_not
  have hEB_ae : E_B =ᵐ[P] ⋃ d : ℕ, Er d := by
    filter_upwards [hae_good] with ω ⟨hU_rec, _⟩
    obtain ⟨hiff, hpref⟩ := isOrdRecTimeAt_iff_and_ordRecPrefixAt_eq X hk hU_rec m
    have hku : k ≤ ordRecordTimeUn X k (m + 1) ω :=
      le_ordRecordTimeUn_of_forall_exists_gt X (Nat.succ_pos m) hU_rec
    refine ⟨fun hω ↦ Set.mem_iUnion.mpr ⟨ordRecordTimeUn X k (m + 1) ω - k, ?_⟩,
      fun hω ↦ ?_⟩
    · have hd_eq : k + (ordRecordTimeUn X k (m + 1) ω - k) = ordRecordTimeUn X k (m + 1) ω :=
        Nat.add_sub_of_le hku
      simp only [Er, Set.mem_ofPred_eq, hd_eq, (hiff _ hku).mpr rfl, hpref, true_and]
      exact hω
    · rcases Set.mem_iUnion.mp hω with ⟨d, hd1, hd2⟩
      have heq := (hiff (k + d) (Nat.le_add_right k d)).mp hd1
      rwa [← heq, hpref] at hd2
  have hlhs_ae :
      (fun ω ↦ ((fun i : Fin (m + 1) ↦ Y i ω), Y (m + 1) ω)) ⁻¹' (B ×ˢ C) =ᵐ[P]
        ⋃ d : ℕ, ⋃ j : ℕ, Edj d j := by
    filter_upwards [hae_good] with ω ⟨hU_rec, _⟩
    obtain ⟨hiff, hpref⟩ := isOrdRecTimeAt_iff_and_ordRecPrefixAt_eq X hk hU_rec m
    have hku : k ≤ ordRecordTimeUn X k (m + 1) ω :=
      le_ordRecordTimeUn_of_forall_exists_gt X (Nat.succ_pos m) hU_rec
    have hlt_succ : ordRecordTimeUn X k (m + 1) ω < ordRecordTimeUn X k (m + 2) ω :=
      ordRecordTimeUn_lt_add_one_of_forall_exists_gt X (Nat.succ_pos m) hU_rec
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun hω ↦ ?_⟩
    · let d := ordRecordTimeUn X k (m + 1) ω - k
      have hd_eq : k + d = ordRecordTimeUn X k (m + 1) ω := Nat.add_sub_of_le hku
      let j := ordRecordTimeUn X k (m + 2) ω - (k + d) - 1
      have hj_eq : ordRecordTimeUn X k (m + 2) ω = (k + d) + j + 1 := by omega
      have hstep := (ordRecordTimeUn_add_one_eq_add_iff X hk (Nat.succ_pos m)
        (Nat.le_add_right k d) j hd_eq.symm).mp hj_eq
      refine Set.mem_iUnion.mpr ⟨d, Set.mem_iUnion.mpr ⟨j,
        ⟨(hiff (k + d) (Nat.le_add_right k d)).mpr hd_eq.symm,
          by simpa only [hd_eq, hpref] using h1⟩,
        hstep.1, hstep.2, by simpa only [Y, ordRecordValueUn_apply, hj_eq] using h2⟩⟩
    · rcases Set.mem_iUnion.mp hω with ⟨d, hj_u⟩
      rcases Set.mem_iUnion.mp hj_u with ⟨j, ⟨hd1, hd2⟩, hj1, hj2, hj3⟩
      have hd_eq : ordRecordTimeUn X k (m + 1) ω = k + d :=
        (hiff (k + d) (Nat.le_add_right k d)).mp hd1
      have hj_eq : ordRecordTimeUn X k (m + 2) ω = k + d + j + 1 :=
        (ordRecordTimeUn_add_one_eq_add_iff X hk (Nat.succ_pos m)
          (Nat.le_add_right k d) j hd_eq).mpr ⟨hj1, hj2⟩
      refine ⟨by simpa only [← hd_eq, hpref] using hd2,
        by simpa only [Y, ordRecordValueUn_apply, hj_eq] using hj3⟩
  have hdisj_d_union : Pairwise (AEDisjoint P on fun d : ℕ ↦ ⋃ j : ℕ, Edj d j) :=
    fun d₁ d₂ hne ↦ (hdisj_Er_ae hne).mono
      (Set.iUnion_subset fun _ ↦ Set.inter_subset_left)
      (Set.iUnion_subset fun _ ↦ Set.inter_subset_left)
  rw [measure_congr hlhs_ae,
    measure_iUnion₀ hdisj_d_union (fun d ↦ (MeasurableSet.iUnion (hEdj_meas d)).nullMeasurableSet),
    setLIntegral_congr hEB_ae,
    lintegral_iUnion₀ (fun d ↦ (hEr_amb d).nullMeasurableSet) hdisj_Er_ae]
  refine tsum_congr fun d ↦ ?_
  rw [measure_iUnion (hdisj_j d) (hEdj_meas d)]
  simp_rw [Edj,
    measure_inter_runningOrderStatSigma_stay_and_jump hindep hident hmeas hcont hk
      (Nat.le_add_right k d) _ (hEr_G d) hC]
  have hterm_meas (j : ℕ) : Measurable (fun ω : Ω ↦
      (ENNReal.ofReal (cdf μ (runningKthOrderStat X k (k + d) ω))) ^ j *
        (ENNReal.ofReal (1 - cdf μ (runningKthOrderStat X k (k + d) ω)) *
          kRecordKernel μ k (runningKthOrderStat X k (k + d) ω) C)) :=
    ((((monotone_cdf μ).measurable.ennreal_ofReal).pow_const j).mul
      (((measurable_const.sub (monotone_cdf μ).measurable).ennreal_ofReal).mul
        ((kRecordKernel μ k).measurable_coe hC))).comp
      (measurable_runningKthOrderStat hmeas k (k + d))
  rw [← lintegral_tsum fun j ↦ (hterm_meas j).aemeasurable]
  refine setLIntegral_congr_fun_ae (hEr_amb d) ?_
  filter_upwards [hae_good] with ω ⟨hU_rec, hcdf⟩ hω
  obtain ⟨hiff, _⟩ := isOrdRecTimeAt_iff_and_ordRecPrefixAt_eq X hk hU_rec m
  have hd_eq : ordRecordTimeUn X k (m + 1) ω = k + d :=
    (hiff (k + d) (Nat.le_add_right k d)).mp hω.1
  have hYm : Y m ω = runningKthOrderStat X k (k + d) ω := by
    simp [Y, ordRecordValueUn_apply, hd_eq]
  have hlt1 : cdf μ (runningKthOrderStat X k (k + d) ω) < 1 := by
    rw [runningKthOrderStat_eq_orderStatistic X hk (Nat.le_add_right k d) ω,
      TauCeti.orderStatistic_def]
    exact hcdf (Tuple.sort (fun l : Fin (k + d) ↦ X l ω) ⟨_, by omega⟩).1
  have hpos : 0 < 1 - cdf μ (runningKthOrderStat X k (k + d) ω) := sub_pos.mpr hlt1
  have hgeom :
      (∑' j : ℕ, (ENNReal.ofReal (cdf μ (runningKthOrderStat X k (k + d) ω))) ^ j *
        ENNReal.ofReal (1 - cdf μ (runningKthOrderStat X k (k + d) ω))) = 1 := by
    have h1_sub : 1 - ENNReal.ofReal (cdf μ (runningKthOrderStat X k (k + d) ω)) =
        ENNReal.ofReal (1 - cdf μ (runningKthOrderStat X k (k + d) ω)) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (cdf_nonneg μ _)]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, h1_sub]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top
  simp_rw [← mul_assoc]
  rw [ENNReal.tsum_mul_right, hgeom, one_mul, hYm]

/-- **Theorem 5.2 (`\label{thm:k-record-kernel}`, ordinary record values of $(U_n)$)**:
Under continuous $F = \text{cdf }(P.\text{map }(X_0))$ and $k \ge 1$, the sequence of record values
$(U_{\mu_{n+1}^{(k)}})_{n \ge 0}$ has the homogeneous Markov-chain path law with initial law
$P.\text{map }(U_{\mu_1^{(k)}})$ and transition kernel
$K_k = \text{kRecordKernel }(P.\text{map }(X_0))\, k$. -/
theorem hasLaw_ordRecordValueUn_markovChainLaw
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    (hcont : Continuous (cdf (P.map (X 0)))) {k : ℕ} (hk : 1 ≤ k) :
    have : IsProbabilityMeasure (P.map (X 0)) :=
      (Measure.isProbabilityMeasure_map_iff (hmeas 0).aemeasurable).mpr inferInstance
    have : IsMarkovKernel (kRecordKernel (P.map (X 0)) k) :=
      isMarkovKernel_kRecordKernel (P.map (X 0)) hcont hk
    HasLaw (fun ω n ↦ ordRecordValueUn X k (n + 1) ω)
      (TauCeti.Probability.markovChainLaw (P.map (ordRecordValueUn X k 1))
        (kRecordKernel (P.map (X 0)) k)) P := by
  intro _ _
  let _ : IsProbabilityMeasure (P.map (ordRecordValueUn X k 1)) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_ordRecordValueUn hmeas k 1).aemeasurable).mpr inferInstance
  rw [TauCeti.Probability.hasLaw_markovChainLaw_iff
    (P.map (ordRecordValueUn X k 1)) (kRecordKernel (P.map (X 0)) k)
    (fun n ↦ (measurable_ordRecordValueUn hmeas k (n + 1)).aemeasurable)]
  exact ⟨rfl, fun m ↦ map_ordRecordValueUn_prefix_succ_eq_compProd hindep hident hmeas hcont hk m⟩

/-- **Theorem 5.2 (`\label{thm:k-record-kernel}`, path-law form)**:
Assume that $F = \text{cdf }(P.\text{map }(X_0))$ is continuous and $k \ge 1$. Then the $k$-record
value process $(R_{n+1}^{(k)})_{n \ge 0}$ has the homogeneous Markov-chain path law with initial
law $P.\text{map }(R_1^{(k)})$ and transition kernel
$K_k = \text{kRecordKernel }(P.\text{map }(X 0))\, k$. -/
theorem hasLaw_kRecordValue_markovChainLaw
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    (hcont : Continuous (cdf (P.map (X 0)))) {k : ℕ} (hk : 1 ≤ k) :
    have : IsProbabilityMeasure (P.map (X 0)) :=
      (Measure.isProbabilityMeasure_map_iff (hmeas 0).aemeasurable).mpr inferInstance
    have : IsMarkovKernel (kRecordKernel (P.map (X 0)) k) :=
      isMarkovKernel_kRecordKernel (P.map (X 0)) hcont hk
    HasLaw (fun ω n ↦ kRecordValue X k (n + 1) ω)
      (TauCeti.Probability.markovChainLaw (P.map (kRecordValue X k 1))
        (kRecordKernel (P.map (X 0)) k)) P := by
  intro _ _
  have h1 : kRecordValue X k 1 = ordRecordValueUn X k 1 := by
    funext ω; rw [kRecordValue_one, ordRecordValueUn_one]
  have hae : (fun ω n ↦ kRecordValue X k (n + 1) ω) =ᵐ[P]
      (fun ω n ↦ ordRecordValueUn X k (n + 1) ω) := by
    filter_upwards [ae_forall_kRecordValue_eq_ordRecordValueUn hindep hident hmeas hcont hk] with
      ω hω
    exact funext fun n ↦ hω (n + 1) (Nat.succ_pos n)
  have hlaw_ord := hasLaw_ordRecordValueUn_markovChainLaw hindep hident hmeas hcont hk
  refine ⟨(measurable_pi_iff.mpr fun n ↦
      measurable_kRecordValue hmeas k (n + 1)).aemeasurable, ?_⟩
  rw [Measure.map_congr hae, h1, hlaw_ord.map_eq]

/-- Prefix-step product formula for the $k$-record sequence $(R_{n+1}^{(k)})_{n \ge 0}$:
for every $m \ge 0$, the joint law of $((R_1^{(k)}, \dots, R_{m+1}^{(k)}), R_{m+2}^{(k)})$ is the
composition product of the prefix law with $K_k = \text{kRecordKernel }(P.\text{map }(X 0))\, k$. -/
theorem map_kRecordValue_prefix_succ_eq_compProd
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    (hcont : Continuous (cdf (P.map (X 0)))) {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    have : IsProbabilityMeasure (P.map (X 0)) :=
      (Measure.isProbabilityMeasure_map_iff (hmeas 0).aemeasurable).mpr inferInstance
    have : IsMarkovKernel (kRecordKernel (P.map (X 0)) k) :=
      isMarkovKernel_kRecordKernel (P.map (X 0)) hcont hk
    P.map (fun ω ↦ ((fun i : Fin (m + 1) ↦ kRecordValue X k (i.1 + 1) ω),
        kRecordValue X k (m + 2) ω)) =
      TauCeti.Probability.prefixLaw P (fun r ω ↦ kRecordValue X k (r + 1) ω) (m + 1) ⊗ₘ
        (kRecordKernel (P.map (X 0)) k).comap
          (fun w : Fin (m + 1) → ℝ ↦ w (Fin.last m)) (measurable_pi_apply (Fin.last m)) := by
  intro _ _
  let _ : IsProbabilityMeasure (P.map (kRecordValue X k 1)) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_kRecordValue hmeas k 1).aemeasurable).mpr inferInstance
  exact ((TauCeti.Probability.hasLaw_markovChainLaw_iff
    (P.map (kRecordValue X k 1)) (kRecordKernel (P.map (X 0)) k)
    (fun r ↦ (measurable_kRecordValue hmeas k (r + 1)).aemeasurable)).mp
    (hasLaw_kRecordValue_markovChainLaw hindep hident hmeas hcont hk)).2 m

/-- **Theorem 5.2 & Corollary 5.4 (`\label{thm:k-record-kernel}`,
`\label{cor:markov-property-records}`, filtered Markov-chain form)**:
Assume that $F = \text{cdf }(P.\text{map }(X_0))$ is continuous and $k \ge 1$. Then the $k$-record
value process $(R_{n+1}^{(k)})_{n \ge 0}$ is a time-homogeneous Markov chain with transition kernel
$K_k = \text{kRecordKernel }(P.\text{map }(X_0))\, k$ with respect to its natural filtration. -/
theorem isMarkovChain_kRecordValue
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    (hcont : Continuous (cdf (P.map (X 0)))) {k : ℕ} (hk : 1 ≤ k) :
    have : IsProbabilityMeasure (P.map (X 0)) :=
      (Measure.isProbabilityMeasure_map_iff (hmeas 0).aemeasurable).mpr inferInstance
    have : IsMarkovKernel (kRecordKernel (P.map (X 0)) k) :=
      isMarkovKernel_kRecordKernel (P.map (X 0)) hcont hk
    TauCeti.Probability.IsMarkovChain
      (Filtration.natural (fun n ↦ kRecordValue X k (n + 1))
        (fun n ↦ (measurable_kRecordValue hmeas k (n + 1)).stronglyMeasurable))
      (fun n ↦ kRecordValue X k (n + 1))
      (kRecordKernel (P.map (X 0)) k) P := by
  intro _ _
  let Y : ℕ → Ω → ℝ := fun n ω ↦ kRecordValue X k (n + 1) ω
  have hY_sm (n : ℕ) : StronglyMeasurable (Y n) :=
    (measurable_kRecordValue hmeas k (n + 1)).stronglyMeasurable
  have hY (n : ℕ) : Measurable (Y n) := (hY_sm n).measurable
  have hℱ := Filtration.natural_eq_comap_prefix Y hY_sm
  have hpre (n : ℕ) : Measurable (fun ω (i : Fin (n + 1)) ↦ Y i ω) :=
    Measurable.of_eval fun i ↦ hY i
  refine ⟨Filtration.adapted_of_eq_comap_prefix hℱ, fun m f hf hb ↦ ?_⟩
  obtain ⟨C, hC⟩ := hb
  have hi : Integrable (fun ω ↦ f (Y (m + 1) ω)) P :=
    ⟨(hf.comp (hY (m + 1))).aestronglyMeasurable,
      .of_bounded (Eventually.of_forall fun ω ↦ hC (Y (m + 1) ω))⟩
  rw [hℱ m]
  have hd := condExp_ae_eq_integral_condDistrib (hpre m) (hY (m + 1)).aemeasurable
    hf.stronglyMeasurable hi
  have heq := condDistrib_ae_eq_of_measure_eq_compProd (hpre m).aemeasurable
    (hY (m + 1)).aemeasurable (by
      simpa only [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def] using
        map_kRecordValue_prefix_succ_eq_compProd hindep hident hmeas hcont hk m)
  filter_upwards [hd, ae_of_ae_map (hpre m).aemeasurable heq] with ω hω hκ
  simpa only [hκ, Kernel.comap_apply, Fin.val_last] using hω

/-! ### 4. Section 5.2: Consequences for Record Values (Corollaries 5.3 and 5.4) -/

/-- **Corollary 5.3 (`\label{cor:strict-increase}`)**:
Assume that $F = \text{cdf }(P.\text{map }(X_0))$ is continuous and $k \ge 1$. Then the sequence
$(R_{n+1}^{(k)})_{n \ge 0}$ is strictly increasing almost surely. -/
theorem ae_strictMono_kRecordValueSeq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    (hcont : Continuous (cdf (P.map (X 0)))) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᵐ ω ∂P, StrictMono (fun n : ℕ ↦ kRecordValue X k (n + 1) ω) := by
  filter_upwards [ae_forall_strictMono_kRecordValue hindep hident hmeas hcont hk] with ω hω
  exact strictMono_nat_of_lt_succ fun n ↦ hω (n + 1) (Nat.succ_pos n)

/-- **Corollary 5.4 (`\label{cor:markov-property-records}`, conditional expectation form)**:
For every bounded Borel function $g : \mathbb{R} \to \mathbb{R}$ and every $n \ge 0$,
$$\mathbb{E}[g(R_{n+2}^{(k)}) \mid \sigma(R_1^{(k)}, \dots, R_{n+1}^{(k)})](\omega)
  = \int_{\mathbb{R}} g(y)\, K_k(R_{n+1}^{(k)}(\omega), dy) \quad \text{a.s.}$$ -/
theorem condExp_kRecordValue_add_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    (hcont : Continuous (cdf (P.map (X 0)))) {k : ℕ} (hk : 1 ≤ k) (n : ℕ)
    {g : ℝ → ℝ} (hg : Measurable g) (hb : ∃ C : ℝ, ∀ y, ‖g y‖ ≤ C) :
    P[fun ω ↦ g (kRecordValue X k (n + 2) ω) |
      Filtration.natural (fun m ↦ kRecordValue X k (m + 1))
        (fun m ↦ (measurable_kRecordValue hmeas k (m + 1)).stronglyMeasurable) n] =ᵐ[P]
      fun ω ↦ ∫ y, g y ∂kRecordKernel (P.map (X 0)) k (kRecordValue X k (n + 1) ω) := by
  let _ : IsProbabilityMeasure (P.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hmeas 0).aemeasurable).mpr inferInstance
  let _ : IsMarkovKernel (kRecordKernel (P.map (X 0)) k) :=
    isMarkovKernel_kRecordKernel (P.map (X 0)) hcont hk
  exact (isMarkovChain_kRecordValue hindep hident hmeas hcont hk).condExp_eq n g hg hb

/-- **Corollary 5.4 (`\label{cor:markov-property-records}`, explicit transition integral form)**:
For every Borel set $A \in \mathcal{B}(\mathbb{R})$ and every $n \ge 0$,
$$\mathbb{P}(R_{n+2}^{(k)} \in A \mid \sigma(R_1^{(k)}, \dots, R_{n+1}^{(k)}))(\omega)
  = \int_{A \cap (R_{n+1}^{(k)}(\omega), \infty)}
      \frac{k\,(1 - F(y))^{k-1}}{(1 - F(R_{n+1}^{(k)}(\omega)))^k}\, dF(y) \quad \text{a.s.}$$ -/
theorem condExp_indicator_kRecordValue_add_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    (hcont : Continuous (cdf (P.map (X 0)))) {k : ℕ} (hk : 1 ≤ k) (n : ℕ)
    {A : Set ℝ} (hA : MeasurableSet A) :
    P[(kRecordValue X k (n + 2) ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) |
      Filtration.natural (fun m ↦ kRecordValue X k (m + 1))
        (fun m ↦ (measurable_kRecordValue hmeas k (m + 1)).stronglyMeasurable) n] =ᵐ[P]
      fun ω ↦ ∫ y in A ∩ Set.Ioi (kRecordValue X k (n + 1) ω),
        (k : ℝ) * (1 - cdf (P.map (X 0)) y) ^ (k - 1) /
          (1 - cdf (P.map (X 0)) (kRecordValue X k (n + 1) ω)) ^ k ∂(P.map (X 0)) := by
  let _ : IsProbabilityMeasure (P.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hmeas 0).aemeasurable).mpr inferInstance
  let _ : IsMarkovKernel (kRecordKernel (P.map (X 0)) k) :=
    isMarkovKernel_kRecordKernel (P.map (X 0)) hcont hk
  have h1 := (isMarkovChain_kRecordValue hindep hident hmeas hcont hk).condExp_indicator_add n 1 hA
  simp only [pow_one] at h1
  filter_upwards [h1, ae_forall_cdf_kRecordValue_lt_one hindep hident hmeas hcont hk] with
    ω hω hcdf
  rw [hω, kRecordKernel_real_apply_of_cdf_lt_one (P.map (X 0)) hk
    (hcdf (n + 1) (Nat.succ_pos n)) hA]

end Papers.arxiv_2607_11283
