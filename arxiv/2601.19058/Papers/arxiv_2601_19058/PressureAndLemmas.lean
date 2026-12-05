module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arantha Ranu, "Failure of the Gibbs
   inequality for continuous potentials", arXiv:2601.19058, https://arxiv.org/abs/2601.19058.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.ThermodynamicFormalism.Pressure
public import PaperLib.Dynamics.HyperbolicMarkovCoding.FlowBasicSet
public import Papers.arxiv_2601_19058.VariationalAndGibbs

import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Basic
import PaperLib.Dynamics.ThermodynamicFormalism.PartitionSum
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Topological Pressure Cylinder Bounds and Lemmas `\label{lemma1}`–`\label{lemma2}`

This module establishes the finite-cylinder pressure bounds and ergodic measure lemmas needed
for Section 5 of Arantha Ranu, *Failure of the Gibbs inequality for continuous potentials*
(`arXiv:2601.19058`):

1. **Topological pressure cylinder bounds on $(Z, \sigma)$**:
   - `measureFreeEnergy_le_topologicalPressure_fullShift`: for every $\sigma$-invariant Borel
     probability measure $\eta$ on $Z$ and continuous potential $\psi : Z \to \mathbb{R}$,
     $h_\eta(\sigma) + \int \psi \, d\eta \le P(\psi)$ (the free-energy upper bound from the
     variational principle, used in Theorem `\label{exist}` to deduce $P(\psi) = -2\mu([\beta]_Z)$).
   - `topologicalPressure_fullShift_le_of_cylinder_sum_le`: exponential growth upper bounds on
     finite-word cylinder partition sums $\sum_{W \in \mathcal{L}_n(Z)} e^{S_n\psi(z_W)}$ bound
     `Dynamics.topologicalPressure fullShiftMap ψ Set.univ` from above.
2. **Lemma `\label{lemma1}` (`exists_nat_lt_inv_mul_log_sum_cyl`)**: for an ergodic measure
   $\eta$ on $Z$, continuous $\psi : Z \to \mathbb{R}$, and $\varepsilon > 0$, for all sufficiently
   large $n$ and any collection $C_1, \dots, C_m$ of $n$-cylinders with
   $\sum_{j=1}^m \eta(C_j) \ge 1/2$,
   $$\frac{1}{n} \log \left(\sum_{j=1}^m e^{S_n\psi(z_j)}\right) >
     h_\eta(\sigma) + \int \psi \, d\eta - \varepsilon.$$
3. **Lemma `\label{lemma2}` (`exists_frequent_word_cylinders`)**: for an ergodic measure $\eta$
   on $Z$ and a word $w$ with $\eta([w]_Z) > 0$, letting $\gamma = \eta([w]_Z)/2$, for all
   sufficiently large $n$ there exists a collection of $n$-cylinders $[W_1]_Z, \dots, [W_m]_Z$
   with $\sum_{j=1}^m \eta([W_j]_Z) > 1/2$ and
   $\sum_{i=0}^{n-|w|} \mathbf{1}_{[w]_Z}(\sigma^i z) > n\gamma$ for every $z \in [W_j]_Z$.

## Main declarations

- `Papers.arxiv_2601_19058.measureFreeEnergy_le_topologicalPressure_fullShift`
- `Papers.arxiv_2601_19058.topologicalPressure_fullShift_le_of_cylinder_sum_le`
- `Papers.arxiv_2601_19058.exists_nat_lt_inv_mul_log_sum_cyl`
- `Papers.arxiv_2601_19058.exists_frequent_word_cylinders`

## Source correspondence

Corresponds to Section 5 (Theorem `\label{exist}`, Lemma `\label{lemma1}`, Lemma `\label{lemma2}`)
of `main.tex`.
-/

@[expose] public section

open ENNReal EReal Filter Finset Function MeasureTheory ProbabilityTheory Set UniformSpace
open scoped Topology Uniformity SetRel NNReal

namespace Papers.arxiv_2601_19058

/-! ### 1. Cylinder entourages, Birkhoff sum distortion, and Gibbs inequality -/

private def windowEntourage (m : ℕ) : SetRel FullShiftSpace FullShiftSpace :=
  {p : FullShiftSpace × FullShiftSpace | ∀ i : ℤ, |i| ≤ (m : ℤ) → p.1 i = p.2 i}

private lemma windowEntourage_mem_uniformity (m : ℕ) :
    windowEntourage m ∈ 𝓤 FullShiftSpace := by
  rw [Pi.uniformity]
  let I : Finset ℤ := Finset.Icc (-(m : ℤ)) (m : ℤ)
  have hmem : (⋂ i ∈ (I : Set ℤ),
      (fun p : FullShiftSpace × FullShiftSpace ↦ (p.1 i, p.2 i)) ⁻¹' Set.diagonal Bool) ∈
      ⨅ i : ℤ,
        Filter.comap (fun p : FullShiftSpace × FullShiftSpace ↦ (p.1 i, p.2 i)) (𝓤 Bool) := by
    refine (Filter.biInter_mem I.finite_toSet).mpr fun i _ ↦ ?_
    refine Filter.mem_iInf_of_mem i (Filter.mem_comap.mpr ⟨Set.diagonal Bool, ?_, fun _ hp ↦ hp⟩)
    rw [DiscreteUniformity.eq_principal_setRelId]
    exact Filter.mem_principal_self _
  refine Filter.mem_of_superset hmem fun p hp i hi ↦ ?_
  simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_diagonal_iff, Finset.mem_coe,
    Finset.mem_Icc, I] at hp
  exact hp i (abs_le.mp hi)

private lemma exists_window_subset_entourage {U : SetRel FullShiftSpace FullShiftSpace}
    (hU : U ∈ 𝓤 FullShiftSpace) :
    ∃ m : ℕ, windowEntourage m ⊆ U := by
  rw [Pi.uniformity, Filter.mem_iInf] at hU
  rcases hU with ⟨I, hI_fin, V, hV, hsub⟩
  let m : ℕ := hI_fin.toFinset.sup Int.natAbs
  refine ⟨m, fun p hp ↦ ?_⟩
  rw [hsub]
  simp only [Set.mem_iInter]
  intro i
  have hi_le : |i.1| ≤ (m : ℤ) := by
    have hle : i.1.natAbs ≤ m := Finset.le_sup (hI_fin.mem_toFinset.mpr i.2)
    have habs : (i.1.natAbs : ℤ) = |i.1| := Int.natCast_natAbs i.1
    omega
  have heq : p.1 i.1 = p.2 i.1 := hp i.1 hi_le
  rcases Filter.mem_comap.mp (hV i) with ⟨W, hW, hWV⟩
  apply hWV
  change (p.1 i.1, p.2 i.1) ∈ W
  rw [heq]
  exact refl_mem_uniformity hW

private lemma exists_window_osc_le {ψ : FullShiftSpace → ℝ} (hψ : Continuous ψ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, ∀ z₁ z₂ : FullShiftSpace,
      (∀ i : ℤ, |i| ≤ (m : ℤ) → z₁ i = z₂ i) → |ψ z₁ - ψ z₂| ≤ ε := by
  obtain ⟨U, hU, hosc⟩ := Dynamics.exists_mem_uniformity_osc_on (F := Set.univ)
    (CompactSpace.uniformContinuous_of_continuous hψ).uniformContinuousOn hε
  obtain ⟨m, hm⟩ := exists_window_subset_entourage hU
  exact ⟨m, fun z₁ z₂ hagree ↦ hosc (Set.mem_univ _) (Set.mem_univ _) (hm hagree)⟩

private lemma exists_bound_abs_continuous (ψ : FullShiftSpace → ℝ) (hψ : Continuous ψ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : FullShiftSpace, |ψ z| ≤ M := by
  obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ hψ.continuousOn
  exact ⟨max C 0, le_max_right _ _, fun z ↦
    (hC z (Set.mem_univ z)).trans (le_max_left _ _)⟩

private lemma birkhoffSum_sub_le_of_agree_window {m : ℕ} {ψ : FullShiftSpace → ℝ} {δ : ℝ}
    (hosc : ∀ z₁ z₂ : FullShiftSpace, (∀ i : ℤ, |i| ≤ (m : ℤ) → z₁ i = z₂ i) → |ψ z₁ - ψ z₂| ≤ δ)
    (n : ℕ) {z₁ z₂ : FullShiftSpace}
    (hagree : ∀ i : ℤ, -(m : ℤ) ≤ i ∧ i < (n : ℤ) + (m : ℤ) → z₁ i = z₂ i) :
    |birkhoffSum fullShiftMap ψ n z₁ - birkhoffSum fullShiftMap ψ n z₂| ≤ (n : ℝ) * δ := by
  induction n with
  | zero => simp [birkhoffSum]
  | succ n ih =>
    rw [birkhoffSum_succ]
    simp only [Pi.add_apply, Function.comp_apply]
    have hprev : |birkhoffSum fullShiftMap ψ n z₁ - birkhoffSum fullShiftMap ψ n z₂| ≤
        (n : ℝ) * δ :=
      ih fun i hi ↦ hagree i ⟨hi.1, by omega⟩
    have hlast : |ψ ((fullShiftMap^[n]) z₁) - ψ ((fullShiftMap^[n]) z₂)| ≤ δ := by
      refine hosc _ _ fun i hi ↦ ?_
      rw [fullShiftMap_iterate_apply, fullShiftMap_iterate_apply]
      have habs := abs_le.mp hi
      exact hagree (i + (n : ℤ)) ⟨by omega, by push_cast; omega⟩
    have htri : |(birkhoffSum fullShiftMap ψ n z₁ + ψ ((fullShiftMap^[n]) z₁)) -
        (birkhoffSum fullShiftMap ψ n z₂ + ψ ((fullShiftMap^[n]) z₂))| ≤
        |birkhoffSum fullShiftMap ψ n z₁ - birkhoffSum fullShiftMap ψ n z₂| +
          |ψ ((fullShiftMap^[n]) z₁) - ψ ((fullShiftMap^[n]) z₂)| := by
      rw [show (birkhoffSum fullShiftMap ψ n z₁ + ψ ((fullShiftMap^[n]) z₁)) -
          (birkhoffSum fullShiftMap ψ n z₂ + ψ ((fullShiftMap^[n]) z₂)) =
        (birkhoffSum fullShiftMap ψ n z₁ - birkhoffSum fullShiftMap ψ n z₂) +
          (ψ ((fullShiftMap^[n]) z₁) - ψ ((fullShiftMap^[n]) z₂)) by ring]
      exact abs_add_le _ _
    have hcast : ((n + 1 : ℕ) : ℝ) * δ = (n : ℝ) * δ + δ := by push_cast; ring
    linarith

private lemma negMulLog_add_mul_le_log_sum_exp {ι : Type*} (s : Finset ι)
    {p a : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i) (hsum1 : ∑ i ∈ s, p i = 1) :
    ∑ i ∈ s, (Real.negMulLog (p i) + p i * a i) ≤ Real.log (∑ i ∈ s, Real.exp (a i)) := by
  have hs_ne : s.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hsum1
    norm_num at hsum1
  let Z : ℝ := ∑ i ∈ s, Real.exp (a i)
  have hZ_pos : 0 < Z :=
    Finset.sum_pos (fun i _ ↦ Real.exp_pos (a i)) hs_ne
  let q : ι → ℝ := fun i ↦ Real.exp (a i) / Z
  have hq_pos : ∀ i ∈ s, 0 < q i := fun i _ ↦ div_pos (Real.exp_pos (a i)) hZ_pos
  have hsumq : ∑ i ∈ s, q i = 1 := by
    dsimp only [q, Z]
    rw [← Finset.sum_div, div_self hZ_pos.ne']
  have hpt : ∀ i ∈ s, Real.negMulLog (p i) + p i * Real.log (q i) ≤ q i - p i := by
    intro i hi
    rcases eq_or_lt_of_le (hp i hi) with hp0 | hp_pos
    · rw [← hp0, Real.negMulLog_zero, zero_mul, add_zero, sub_zero]
      exact (hq_pos i hi).le
    · have hqi := hq_pos i hi
      rw [Real.negMulLog_def]
      have hlog := Real.log_le_sub_one_of_pos (div_pos hqi hp_pos)
      rw [Real.log_div hqi.ne' hp_pos.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
      rw [mul_sub, mul_sub, mul_div_cancel₀ _ hp_pos.ne', mul_one] at hmul
      linarith [show -p i * Real.log (p i) = -(p i * Real.log (p i)) by ring]
  have hsum_le : ∑ i ∈ s, (Real.negMulLog (p i) + p i * Real.log (q i)) ≤ 0 := by
    calc ∑ i ∈ s, (Real.negMulLog (p i) + p i * Real.log (q i))
        ≤ ∑ i ∈ s, (q i - p i) := Finset.sum_le_sum hpt
      _ = ∑ i ∈ s, q i - ∑ i ∈ s, p i := Finset.sum_sub_distrib _ _
      _ = 0 := by rw [hsumq, hsum1, _root_.sub_self]
  have hrewrite : ∑ i ∈ s, (Real.negMulLog (p i) + p i * Real.log (q i)) =
      ∑ i ∈ s, (Real.negMulLog (p i) + p i * a i) - Real.log Z := by
    have hterm : ∀ i ∈ s, Real.negMulLog (p i) + p i * Real.log (q i) =
        (Real.negMulLog (p i) + p i * a i) - p i * Real.log Z := by
      intro i _
      dsimp only [q]
      rw [Real.log_div (Real.exp_pos _).ne' hZ_pos.ne', Real.log_exp]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1, one_mul]
  linarith

/-! ### 2. Shifted finite-word cylinders and free-energy / pressure bounds -/

private def shiftedWordCylAt (m n : ℕ) (w : Fin n → Bool) : Set FullShiftSpace :=
  {z : FullShiftSpace | ∀ i : Fin n, z ((i.1 : ℤ) - (m : ℤ)) = w i}

private lemma shiftedWordCylAt_eq_preimage (m n : ℕ) (w : Fin n → Bool) :
    shiftedWordCylAt m n w =
      ⇑(fullShiftMap.toEquiv ^ (-(m : ℤ))) ⁻¹' wordCyl (List.ofFn w) := by
  ext z
  simp only [shiftedWordCylAt, Set.mem_ofPred_eq, Set.mem_preimage, mem_wordCyl_iff,
    List.length_ofFn, List.getElem_ofFn, zpow_neg, zpow_natCast, Equiv.Perm.inv_def]
  have hiter : ∀ k : ℕ, ((fullShiftMap.toEquiv ^ k).symm z) = (fullShiftMap.symm^[k]) z := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ, Equiv.Perm.mul_def, Equiv.symm_trans_apply, ih]
      exact (Function.iterate_succ_apply' fullShiftMap.symm k z).symm
  rw [hiter m]
  refine ⟨fun h i hi ↦ ?_, fun h i ↦ ?_⟩
  · rw [fullShiftMap_symm_iterate_apply]
    exact h ⟨i, hi⟩
  · have h1 := h i.1 i.2
    rwa [fullShiftMap_symm_iterate_apply] at h1

private lemma measurableSet_shiftedWordCylAt (m n : ℕ) (w : Fin n → Bool) :
    MeasurableSet (shiftedWordCylAt m n w) := by
  rw [shiftedWordCylAt_eq_preimage]
  exact (continuous_fullShiftMap_zpow _).measurable (measurableSet_wordCyl _)

private lemma shiftedWordCylAt_nonempty (m n : ℕ) (w : Fin n → Bool) :
    (shiftedWordCylAt m n w).Nonempty := by
  refine ⟨fun k : ℤ ↦ if hk : 0 ≤ k + (m : ℤ) ∧ (k + (m : ℤ)).toNat < n then
    w ⟨(k + (m : ℤ)).toNat, hk.2⟩ else false, fun i ↦ ?_⟩
  have hidx : ((i.1 : ℤ) - (m : ℤ)) + (m : ℤ) = (i.1 : ℤ) := by omega
  have hk : 0 ≤ ((i.1 : ℤ) - (m : ℤ)) + (m : ℤ) ∧
      (((i.1 : ℤ) - (m : ℤ)) + (m : ℤ)).toNat < n := by
    rw [hidx]; exact ⟨by omega, i.2⟩
  dsimp only [shiftedWordCylAt]
  rw [dite_eq_left_of_eq_true (eq_true hk)]
  congr 1; ext; simp [hidx]

private lemma pairwiseDisjoint_shiftedWordCylAt (m n : ℕ) :
    (Set.univ : Set (Fin n → Bool)).PairwiseDisjoint (shiftedWordCylAt m n) := by
  intro w₁ _ w₂ _ hne
  refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
  apply hne
  ext i
  rw [← hz₁ i, ← hz₂ i]

private lemma iUnion_shiftedWordCylAt (m n : ℕ) :
    (⋃ w : Fin n → Bool, shiftedWordCylAt m n w) = Set.univ := by
  ext z
  simp only [Set.mem_iUnion, shiftedWordCylAt, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  exact ⟨fun i : Fin n ↦ z ((i.1 : ℤ) - (m : ℤ)), fun _ ↦ rfl⟩

private lemma sum_negMulLog_shiftedWordCylAt {η : Measure FullShiftSpace}
    (hmp : MeasurePreserving fullShiftMap η η) (m n : ℕ) :
    ∑ w : Fin n → Bool, Real.negMulLog (η.real (shiftedWordCylAt m n w)) =
      partitionEntropy η (unitCylinderPartition.dynamicalRefinement fullShiftMap n) := by
  have hmeas_eq : ∀ w : Fin n → Bool,
      η.real (shiftedWordCylAt m n w) = η.real (wordCyl (List.ofFn w)) := by
    intro w
    rw [shiftedWordCylAt_eq_preimage, Measure.real,
      measure_fullShiftMap_zpow_preimage hmp (-(m : ℤ)) (measurableSet_wordCyl _)]
    rfl
  simp_rw [hmeas_eq]
  rw [partitionEntropy_def]
  symm
  classical
  refine Finset.sum_nbij'
    (fun A ↦ if h : ∃ w : Fin n → Bool, wordCyl (List.ofFn w) = A then
      Classical.choose h else fun _ ↦ false)
    (fun w ↦ wordCyl (List.ofFn w))
    ?_ ?_ ?_ ?_ ?_
  · intro A _; exact Finset.mem_univ _
  · intro w _
    exact mem_parts_dynamicalRefinement_unitCylinderPartition_iff.mpr
      ⟨List.ofFn w, by simp, rfl⟩
  · intro A hA
    obtain ⟨w, hwn, rfl⟩ := mem_parts_dynamicalRefinement_unitCylinderPartition_iff.mp hA
    have hex : ∃ w' : Fin n → Bool, wordCyl (List.ofFn w') = wordCyl w := by
      refine ⟨fun i : Fin n ↦ w[i.1]'(hwn ▸ i.2), ?_⟩
      congr 1; apply List.ext_getElem <;> simp [hwn]
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    exact Classical.choose_spec hex
  · intro w _
    have hex : ∃ w' : Fin n → Bool, wordCyl (List.ofFn w') = wordCyl (List.ofFn w) := ⟨w, rfl⟩
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    have hcyl := Classical.choose_spec hex
    ext i
    have hmem : (fun k : ℤ ↦ if hk : 0 ≤ k ∧ k.toNat < n then w ⟨k.toNat, hk.2⟩ else false) ∈
        wordCyl (List.ofFn w) := by
      intro k hk
      have hk' : k < n := by simpa using hk
      have hcond : 0 ≤ (k : ℤ) ∧ (k : ℤ).toNat < n := ⟨by omega, by simpa using hk'⟩
      dsimp only
      rw [dite_eq_left_of_eq_true (eq_true hcond)]
      simp
    rw [← hcyl] at hmem
    have h1 := hmem i.1 (by simp)
    simp only [List.getElem_ofFn, Int.toNat_natCast] at h1
    rw [dite_eq_left_of_eq_true (eq_true ⟨by omega, i.2⟩)] at h1
    exact h1.symm
  · intro A hA
    obtain ⟨w, hwn, rfl⟩ := mem_parts_dynamicalRefinement_unitCylinderPartition_iff.mp hA
    have hex : ∃ w' : Fin n → Bool, wordCyl (List.ofFn w') = wordCyl w := by
      refine ⟨fun i : Fin n ↦ w[i.1]'(hwn ▸ i.2), ?_⟩
      congr 1; apply List.ext_getElem <;> simp [hwn]
    rw [dite_eq_left_of_eq_true (eq_true hex), Classical.choose_spec hex]

private lemma integrable_birkhoffSum_fullShift {ψ : FullShiftSpace → ℝ}
    (hψ : Continuous ψ) {η : Measure FullShiftSpace} [IsProbabilityMeasure η] (n : ℕ) :
    Integrable (birkhoffSum fullShiftMap ψ n) η := by
  induction n with
  | zero =>
    have h0 : birkhoffSum fullShiftMap ψ 0 = fun _ ↦ 0 := funext fun _ ↦ by simp [birkhoffSum]
    rw [h0]
    exact integrable_zero _ _ _
  | succ k ihk =>
    have hstep : birkhoffSum fullShiftMap ψ (k + 1) =
        fun z ↦ birkhoffSum fullShiftMap ψ k z + ψ ((fullShiftMap^[k]) z) :=
      funext fun z ↦ congrFun (birkhoffSum_succ _ _ _) z
    rw [hstep]
    exact ihk.add ((hψ.comp (fullShiftMap.continuous.iterate k)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))

/-- For every $\sigma$-invariant Borel probability measure $\eta$ on $(Z, \sigma)$ and every
continuous potential $\psi : Z \to \mathbb{R}$, the measure-theoretic free energy satisfies
$h_\eta(\sigma) + \int \psi \, d\eta \le P(\psi)$. -/
theorem measureFreeEnergy_le_topologicalPressure_fullShift {ψ : FullShiftSpace → ℝ}
    (hψ : Continuous ψ) {η : Measure FullShiftSpace} [IsProbabilityMeasure η]
    (hmp : MeasurePreserving fullShiftMap η η) :
    ((Dynamics.measureFreeEnergy fullShiftMap ψ η : ℝ) : EReal) ≤
      Dynamics.topologicalPressure fullShiftMap ψ Set.univ := by
  rw [Dynamics.topologicalPressure_eq_spanTopologicalPressure
    Set.univ
    (CompactSpace.uniformContinuous_of_continuous hψ)
    (by obtain ⟨M, _, hM⟩ := exists_bound_abs_continuous ψ hψ
        exact ⟨-M, fun z ↦ neg_le_of_abs_le (hM z)⟩)]
  refine Dynamics.ereal_le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨m, hosc_m⟩ := exists_window_osc_le hψ (by linarith : 0 < ε / 2)
  let U := windowEntourage m
  have hU : U ∈ 𝓤 FullShiftSpace := windowEntourage_mem_uniformity m
  have hspan_le : ((Dynamics.measureFreeEnergy fullShiftMap ψ η : ℝ) : EReal) ≤
      Dynamics.spanPressureEntourage fullShiftMap ψ Set.univ U + (ε : EReal) := by
    rw [Dynamics.spanPressureEntourage_def]
    have hbdd : BddBelow ((fun k : ℕ ↦
        partitionEntropy η (unitCylinderPartition.dynamicalRefinement fullShiftMap k) /
          (k : ℝ)) '' Set.Ici 1) :=
      ⟨0, by rintro _ ⟨k, _, rfl⟩
             exact div_nonneg (partitionEntropy_nonneg _) (Nat.cast_nonneg k)⟩
    have hinf_le : ∀ k : ℕ, 1 ≤ k →
        (k : ℝ) * (kolmogorovSinaiEntropy fullShiftMap η).toReal ≤
          partitionEntropy η (unitCylinderPartition.dynamicalRefinement fullShiftMap k) := by
      intro k hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have hle : (kolmogorovSinaiEntropy fullShiftMap η).toReal ≤
          partitionEntropy η (unitCylinderPartition.dynamicalRefinement fullShiftMap k) /
            (k : ℝ) := by
        rw [kolmogorovSinaiEntropy_fullShift_eq_dynamicalPartitionEntropy hmp,
          ENNReal.toReal_ofReal (dynamicalPartitionEntropy_nonneg _ _),
          dynamicalPartitionEntropy_def]
        exact csInf_le hbdd ⟨k, Set.mem_Ici.mpr hk, rfl⟩
      linarith [(le_div_iff₀ hk_pos).mp hle]
    have hint_ψ : Integrable ψ η :=
      hψ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace ψ)
    have hint_birk : ∀ n : ℕ, ∫ z, birkhoffSum fullShiftMap ψ n z ∂η =
        (n : ℝ) * ∫ z, ψ z ∂η := by
      intro n; induction n with
      | zero => simp [birkhoffSum]
      | succ n ih =>
        have hint_n := integrable_birkhoffSum_fullShift hψ (η := η) n
        have hint_last : Integrable (fun z ↦ ψ ((fullShiftMap^[n]) z)) η :=
          (hψ.comp (fullShiftMap.continuous.iterate n)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hstep : birkhoffSum fullShiftMap ψ (n + 1) =
            fun z ↦ birkhoffSum fullShiftMap ψ n z + ψ ((fullShiftMap^[n]) z) :=
          funext fun z ↦ congrFun (birkhoffSum_succ _ _ _) z
        have hcomp_int : ∫ z, ψ ((fullShiftMap^[n]) z) ∂η = ∫ z, ψ z ∂η := by
          conv_rhs => rw [← (hmp.iterate n).map_eq]
          exact (integral_map
            ((fullShiftMap.continuous.iterate n).measurable.aemeasurable)
            hψ.aestronglyMeasurable).symm
        rw [hstep, integral_add hint_n hint_last, ih, hcomp_int]
        push_cast; ring
    have hmain_n : ∀ n : ℕ, 1 ≤ n →
        ENNReal.ofReal (Real.exp ((n : ℝ) *
          (Dynamics.measureFreeEnergy fullShiftMap ψ η - ε))) ≤
          Dynamics.spanPartitionSum fullShiftMap ψ Set.univ U n := by
      intro n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      refine le_iInf₂ fun s hs ↦ ?_
      let N := n + 2 * m
      have hN1 : 1 ≤ N := by omega
      let rep : (Fin N → Bool) → FullShiftSpace := fun w ↦ (shiftedWordCylAt_nonempty m N w).some
      have hrep_mem : ∀ w, rep w ∈ shiftedWordCylAt m N w :=
        fun w ↦ (shiftedWordCylAt_nonempty m N w).some_mem
      have hagree_cyl : ∀ (w : Fin N → Bool) (z : FullShiftSpace),
          z ∈ shiftedWordCylAt m N w →
            ∀ i : ℤ, -(m : ℤ) ≤ i ∧ i < (n : ℤ) + (m : ℤ) → z i = rep w i := by
        intro w z hz i hi
        have hk_lt : (i + (m : ℤ)).toNat < N := by omega
        have hk_eq : (((i + (m : ℤ)).toNat : ℕ) : ℤ) - (m : ℤ) = i := by omega
        have h1 := hz ⟨(i + (m : ℤ)).toNat, hk_lt⟩
        have h2 := hrep_mem w ⟨(i + (m : ℤ)).toNat, hk_lt⟩
        rw [hk_eq] at h1 h2
        exact h1.trans h2.symm
      have hint_n := integrable_birkhoffSum_fullShift hψ (η := η) n
      have hpair : Pairwise (Disjoint on shiftedWordCylAt m N) := fun w₁ w₂ hne ↦
        pairwiseDisjoint_shiftedWordCylAt m N (Set.mem_univ w₁) (Set.mem_univ w₂) hne
      have hint_decomp : ∫ z, birkhoffSum fullShiftMap ψ n z ∂η =
          ∑ w : Fin N → Bool, ∫ z in shiftedWordCylAt m N w, birkhoffSum fullShiftMap ψ n z ∂η := by
        rw [← setIntegral_univ, ← iUnion_shiftedWordCylAt m N,
          integral_iUnion (fun w ↦ measurableSet_shiftedWordCylAt m N w)
            hpair hint_n.integrableOn, tsum_fintype]
      have hint_cyl_le : ∀ w : Fin N → Bool,
          ∫ z in shiftedWordCylAt m N w, birkhoffSum fullShiftMap ψ n z ∂η ≤
            η.real (shiftedWordCylAt m N w) *
              (birkhoffSum fullShiftMap ψ n (rep w) + (n : ℝ) * (ε / 2)) := by
        intro w
        have hpt : ∀ z ∈ shiftedWordCylAt m N w,
            birkhoffSum fullShiftMap ψ n z ≤
              birkhoffSum fullShiftMap ψ n (rep w) + (n : ℝ) * (ε / 2) := by
          intro z hz
          have hdist := birkhoffSum_sub_le_of_agree_window hosc_m n (hagree_cyl w z hz)
          linarith [(le_abs_self _).trans hdist]
        calc ∫ z in shiftedWordCylAt m N w, birkhoffSum fullShiftMap ψ n z ∂η
            ≤ ∫ _ in shiftedWordCylAt m N w,
                (birkhoffSum fullShiftMap ψ n (rep w) + (n : ℝ) * (ε / 2)) ∂η :=
              setIntegral_mono_on hint_n.integrableOn
                (integrableOn_const (hs := measure_ne_top η _))
                (measurableSet_shiftedWordCylAt m N w) hpt
          _ = η.real (shiftedWordCylAt m N w) *
                (birkhoffSum fullShiftMap ψ n (rep w) + (n : ℝ) * (ε / 2)) := by
              rw [setIntegral_const, smul_eq_mul]
      have hp_sum1 : ∑ w : Fin N → Bool, η.real (shiftedWordCylAt m N w) = 1 := by
        have hmeas_univ : η (⋃ w : Fin N → Bool, shiftedWordCylAt m N w) = 1 := by
          rw [iUnion_shiftedWordCylAt, measure_univ]
        rw [measure_iUnion hpair
          (fun w ↦ measurableSet_shiftedWordCylAt m N w), tsum_fintype] at hmeas_univ
        have hsum_real := congrArg ENNReal.toReal hmeas_univ
        rw [ENNReal.toReal_sum (fun w _ ↦ measure_ne_top η _), ENNReal.toReal_one] at hsum_real
        exact hsum_real
      have hgibbs := negMulLog_add_mul_le_log_sum_exp (Finset.univ : Finset (Fin N → Bool))
        (p := fun w ↦ η.real (shiftedWordCylAt m N w))
        (a := fun w ↦ birkhoffSum fullShiftMap ψ n (rep w))
        (fun _ _ ↦ measureReal_nonneg) hp_sum1
      have hent_le : (n : ℝ) * (kolmogorovSinaiEntropy fullShiftMap η).toReal ≤
          ∑ w : Fin N → Bool, Real.negMulLog (η.real (shiftedWordCylAt m N w)) := by
        rw [sum_negMulLog_shiftedWordCylAt hmp m N]
        have hnN : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : n ≤ N)
        exact (mul_le_mul_of_nonneg_right hnN ENNReal.toReal_nonneg).trans (hinf_le N hN1)
      have hcov_ex : ∀ w : Fin N → Bool, ∃ y ∈ s,
          ∀ j : ℕ, j < n → ((fullShiftMap^[j]) (rep w), (fullShiftMap^[j]) y) ∈ U := by
        intro w
        obtain ⟨y, hy_s, hy_ball⟩ := hs.2 (Set.mem_univ (rep w))
        simp only [Dynamics.dynEntourage, Set.mem_iInter, Set.mem_preimage, Prod.map_iterate,
          Prod.map_apply] at hy_ball
        exact ⟨y, hy_s, hy_ball⟩
      let covIdx : (Fin N → Bool) → FullShiftSpace := fun w ↦ (hcov_ex w).choose
      have hcov_mem : ∀ w, covIdx w ∈ s := fun w ↦ (hcov_ex w).choose_spec.1
      have hcov_rel : ∀ w (j : ℕ), j < n →
          ((fullShiftMap^[j]) (rep w), (fullShiftMap^[j]) (covIdx w)) ∈ U :=
        fun w j hj ↦ (hcov_ex w).choose_spec.2 j hj
      have hcov_inj : Set.InjOn covIdx (Finset.univ : Finset (Fin N → Bool)) := by
        intro w₁ _ w₂ _ heq
        ext k
        have hk_lt : (k.1 : ℤ) < (n : ℤ) + 2 * (m : ℤ) := by exact_mod_cast k.2
        let idx : ℤ := (k.1 : ℤ) - (m : ℤ)
        have hdecomp : ∃ (j : ℕ) (i : ℤ), j < n ∧ |i| ≤ (m : ℤ) ∧ idx = (j : ℤ) + i := by
          dsimp only [idx]
          by_cases hlow : (k.1 : ℤ) - (m : ℤ) < 0
          · refine ⟨0, (k.1 : ℤ) - (m : ℤ), hn, ?_, by omega⟩
            rw [abs_le]; exact ⟨by omega, by omega⟩
          · by_cases hhigh : (n : ℤ) ≤ (k.1 : ℤ) - (m : ℤ)
            · refine ⟨n - 1, ((k.1 : ℤ) - (m : ℤ)) - ((n - 1 : ℕ) : ℤ),
                by omega, ?_, by omega⟩
              rw [abs_le]; exact ⟨by omega, by omega⟩
            · refine ⟨((k.1 : ℤ) - (m : ℤ)).toNat, 0, by omega, ?_, by omega⟩
              rw [abs_le]; exact ⟨by omega, by omega⟩
        obtain ⟨j, i, hj, hi, hidx_eq⟩ := hdecomp
        have h1 : (fullShiftMap^[j]) (rep w₁) i = (fullShiftMap^[j]) (covIdx w₁) i :=
          hcov_rel w₁ j hj i hi
        have h2 : (fullShiftMap^[j]) (rep w₂) i = (fullShiftMap^[j]) (covIdx w₂) i :=
          hcov_rel w₂ j hj i hi
        rw [fullShiftMap_iterate_apply, fullShiftMap_iterate_apply, add_comm i, ← hidx_eq] at h1 h2
        rw [← hrep_mem w₁ k, ← hrep_mem w₂ k]
        change rep w₁ idx = rep w₂ idx
        rw [h1, h2, heq]
      have hcov_each : ∀ w : Fin N → Bool,
          Real.exp (birkhoffSum fullShiftMap ψ n (rep w)) ≤
            Real.exp ((n : ℝ) * (ε / 2)) * Real.exp (birkhoffSum fullShiftMap ψ n (covIdx w)) := by
        intro w
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hsum_diff : ∀ k ≤ n, birkhoffSum fullShiftMap ψ k (rep w) -
            birkhoffSum fullShiftMap ψ k (covIdx w) ≤ (k : ℝ) * (ε / 2) := by
          intro k hk; induction k with
          | zero => simp [birkhoffSum]
          | succ k ihk =>
            rw [birkhoffSum_succ]
            simp only [Pi.add_apply, Function.comp_apply]
            have h1 := ihk (by omega)
            have h2 : ψ ((fullShiftMap^[k]) (rep w)) - ψ ((fullShiftMap^[k]) (covIdx w)) ≤ ε / 2 :=
              (le_abs_self _).trans (hosc_m _ _ (hcov_rel w k (by omega)))
            have hcast : ((k + 1 : ℕ) : ℝ) * (ε / 2) = (k : ℝ) * (ε / 2) + ε / 2 := by
              push_cast; ring
            linarith
        linarith [hsum_diff n le_rfl]
      classical
      have hsum_exp_le : ∑ w : Fin N → Bool, Real.exp (birkhoffSum fullShiftMap ψ n (rep w)) ≤
          Real.exp ((n : ℝ) * (ε / 2)) *
            ∑ x ∈ s, Real.exp (birkhoffSum fullShiftMap ψ n x) := by
        calc ∑ w : Fin N → Bool, Real.exp (birkhoffSum fullShiftMap ψ n (rep w))
            ≤ ∑ w : Fin N → Bool,
                Real.exp ((n : ℝ) * (ε / 2)) *
                  Real.exp (birkhoffSum fullShiftMap ψ n (covIdx w)) :=
              Finset.sum_le_sum fun w _ ↦ hcov_each w
          _ = Real.exp ((n : ℝ) * (ε / 2)) *
                ∑ w : Fin N → Bool, Real.exp (birkhoffSum fullShiftMap ψ n (covIdx w)) := by
              rw [← Finset.mul_sum]
          _ = Real.exp ((n : ℝ) * (ε / 2)) *
                ∑ x ∈ Finset.univ.image covIdx, Real.exp (birkhoffSum fullShiftMap ψ n x) := by
              rw [Finset.sum_image hcov_inj]
          _ ≤ Real.exp ((n : ℝ) * (ε / 2)) *
                ∑ x ∈ s, Real.exp (birkhoffSum fullShiftMap ψ n x) := by
              refine mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ ?_)
                  (fun _ _ _ ↦ (Real.exp_pos _).le))
                (Real.exp_pos _).le
              obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hx
              exact hcov_mem w
      have hfree_bound : (n : ℝ) * (Dynamics.measureFreeEnergy fullShiftMap ψ η - ε) ≤
          Real.log (∑ x ∈ s, Real.exp (birkhoffSum fullShiftMap ψ n x)) := by
        have hs_ne : s.Nonempty := hs.nonempty Set.univ_nonempty
        have hs_pos : 0 < ∑ x ∈ s, Real.exp (birkhoffSum fullShiftMap ψ n x) :=
          Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hs_ne
        have hZ_pos : 0 < ∑ w : Fin N → Bool, Real.exp (birkhoffSum fullShiftMap ψ n (rep w)) :=
          Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
        have hlog_le :
            Real.log (∑ w : Fin N → Bool, Real.exp (birkhoffSum fullShiftMap ψ n (rep w))) ≤
              (n : ℝ) * (ε / 2) +
                Real.log (∑ x ∈ s, Real.exp (birkhoffSum fullShiftMap ψ n x)) := by
          rw [← Real.log_exp ((n : ℝ) * (ε / 2)),
            ← Real.log_mul (Real.exp_pos _).ne' hs_pos.ne']
          exact Real.log_le_log hZ_pos hsum_exp_le
        have hint_bound : (n : ℝ) * ∫ z, ψ z ∂η ≤
            ∑ w : Fin N → Bool, η.real (shiftedWordCylAt m N w) *
              birkhoffSum fullShiftMap ψ n (rep w) + (n : ℝ) * (ε / 2) := by
          calc (n : ℝ) * ∫ z, ψ z ∂η
              = ∑ w : Fin N → Bool,
                  ∫ z in shiftedWordCylAt m N w, birkhoffSum fullShiftMap ψ n z ∂η := by
                rw [← hint_birk n, hint_decomp]
            _ ≤ ∑ w : Fin N → Bool, η.real (shiftedWordCylAt m N w) *
                  (birkhoffSum fullShiftMap ψ n (rep w) + (n : ℝ) * (ε / 2)) :=
                Finset.sum_le_sum fun w _ ↦ hint_cyl_le w
            _ = ∑ w : Fin N → Bool, η.real (shiftedWordCylAt m N w) *
                  birkhoffSum fullShiftMap ψ n (rep w) +
                (∑ w : Fin N → Bool, η.real (shiftedWordCylAt m N w)) * ((n : ℝ) * (ε / 2)) := by
                simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
            _ = ∑ w : Fin N → Bool, η.real (shiftedWordCylAt m N w) *
                  birkhoffSum fullShiftMap ψ n (rep w) + (n : ℝ) * (ε / 2) := by
                rw [hp_sum1, one_mul]
        rw [Dynamics.measureFreeEnergy_def]
        have hsum_split : ∑ w : Fin N → Bool,
            (Real.negMulLog (η.real (shiftedWordCylAt m N w)) +
              η.real (shiftedWordCylAt m N w) * birkhoffSum fullShiftMap ψ n (rep w)) =
            (∑ w : Fin N → Bool, Real.negMulLog (η.real (shiftedWordCylAt m N w))) +
              ∑ w : Fin N → Bool, η.real (shiftedWordCylAt m N w) *
                birkhoffSum fullShiftMap ψ n (rep w) := Finset.sum_add_distrib
        linarith
      calc ENNReal.ofReal (Real.exp ((n : ℝ) *
              (Dynamics.measureFreeEnergy fullShiftMap ψ η - ε)))
          ≤ ENNReal.ofReal (Real.exp (Real.log
              (∑ x ∈ s, Real.exp (birkhoffSum fullShiftMap ψ n x)))) :=
            ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hfree_bound)
        _ = ENNReal.ofReal (∑ x ∈ s, Real.exp (birkhoffSum fullShiftMap ψ n x)) := by
            have hs_ne : s.Nonempty := hs.nonempty Set.univ_nonempty
            have hs_pos : 0 < ∑ x ∈ s, Real.exp (birkhoffSum fullShiftMap ψ n x) :=
              Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hs_ne
            rw [Real.exp_log hs_pos]
        _ = ∑ x ∈ s, ENNReal.ofReal (Real.exp (birkhoffSum fullShiftMap ψ n x)) :=
            ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ (Real.exp_pos _).le
    have hgrowth : ((Dynamics.measureFreeEnergy fullShiftMap ψ η - ε : ℝ) : EReal) ≤
        ExpGrowth.expGrowthSup (Dynamics.spanPartitionSum fullShiftMap ψ Set.univ U) := by
      refine Frequently.le_expGrowthSup (Filter.Eventually.frequently ?_)
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      rw [← EReal.coe_natCast, ← EReal.coe_mul, EReal.exp_coe, mul_comm _ (n : ℝ)]
      exact hmain_n n hn
    have hadd_eq : ((Dynamics.measureFreeEnergy fullShiftMap ψ η : ℝ) : EReal) =
        ((Dynamics.measureFreeEnergy fullShiftMap ψ η - ε : ℝ) : EReal) + (ε : EReal) := by
      rw [← EReal.coe_add, _root_.sub_add_cancel]
    rw [hadd_eq]
    exact add_le_add_left hgrowth _
  exact hspan_le.trans (add_le_add_left
    (le_iSup₂ (f := fun U (_ : U ∈ 𝓤 FullShiftSpace) ↦
      Dynamics.spanPressureEntourage fullShiftMap ψ Set.univ U) U hU) _)

/-- If the finite-word cylinder partition sums on $(Z, \sigma)$ satisfy
$\sum_{W \in \mathcal{L}_n(Z)} e^{S_n\psi(z_W)} \le C e^{n r}$ for all $n \ge 1$ and arbitrary
cylinder representatives $z_W \in [W]_Z$, then $P(\psi) \le r$. -/
theorem topologicalPressure_fullShift_le_of_cylinder_sum_le {ψ : FullShiftSpace → ℝ}
    (hψ : Continuous ψ) {C r : ℝ} (hC : 0 < C)
    (hsum : ∀ n : ℕ, 1 ≤ n → ∃ z_of : (Fin n → Bool) → FullShiftSpace,
      (∀ w, z_of w ∈ wordCyl (List.ofFn w)) ∧
      ∑ w : Fin n → Bool, Real.exp (birkhoffSum fullShiftMap ψ n (z_of w)) ≤
        C * Real.exp ((n : ℝ) * r)) :
    Dynamics.topologicalPressure fullShiftMap ψ Set.univ ≤ (r : EReal) := by
  rw [Dynamics.topologicalPressure_eq_spanTopologicalPressure
    Set.univ
    (CompactSpace.uniformContinuous_of_continuous hψ)
    (by obtain ⟨M, _, hM⟩ := exists_bound_abs_continuous ψ hψ
        exact ⟨-M, fun z ↦ neg_le_of_abs_le (hM z)⟩),
    Dynamics.spanTopologicalPressure_def]
  refine iSup₂_le fun U hU ↦ ?_
  obtain ⟨m, hmU⟩ := exists_window_subset_entourage hU
  obtain ⟨M, hM0, hM⟩ := exists_bound_abs_continuous ψ hψ
  rw [Dynamics.spanPressureEntourage_def, ExpGrowth.expGrowthSup_le_iff]
  intro b hb
  induction b with
  | bot => exact absurd hb not_lt_bot
  | top =>
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [EReal.top_mul_of_pos (Nat.cast_pos'.mpr hn), EReal.exp_top]; exact le_top
  | coe β =>
    have hb' : r < β := EReal.coe_lt_coe_iff.mp hb
    have hgap : 0 < β - r := sub_pos.mpr hb'
    let K : ℝ := Real.exp (2 * (m : ℝ) * M + 2 * (m : ℝ) * r) * C
    have hK_pos : 0 < K := mul_pos (Real.exp_pos _) hC
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge (Real.log K / (β - r))
    filter_upwards [Filter.eventually_ge_atTop (max N₀ 1)] with n hn
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    let N := n + 2 * m
    have hN1 : 1 ≤ N := by omega
    obtain ⟨y_of, hy_mem, hsum_N⟩ := hsum N hN1
    let x_of : (Fin N → Bool) → FullShiftSpace := fun w ↦ (fullShiftMap^[m]) (y_of w)
    classical
    let s : Finset FullShiftSpace := Finset.univ.image x_of
    have hs_span : Dynamics.IsDynSpanningOf fullShiftMap Set.univ U n (s : Set FullShiftSpace) := by
      refine ⟨Set.subset_univ _, fun z _ ↦ ?_⟩
      let wz : Fin N → Bool := fun k ↦ z ((k.1 : ℤ) - (m : ℤ))
      refine ⟨x_of wz, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨wz, Finset.mem_univ _, rfl⟩), ?_⟩
      simp only [Dynamics.dynEntourage, Set.mem_iInter, Set.mem_preimage, Prod.map_iterate,
        Prod.map_apply]
      intro j hj
      refine hmU fun i hi ↦ ?_
      have hi_abs := abs_le.mp hi
      dsimp only [x_of]
      rw [← Function.iterate_add_apply, fullShiftMap_iterate_apply, fullShiftMap_iterate_apply]
      have hk_lt : (i + (j : ℤ) + (m : ℤ)).toNat < N := by omega
      have hmem := hy_mem wz (i + (j : ℤ) + (m : ℤ)).toNat (by simpa using hk_lt)
      simp only [List.getElem_ofFn, wz] at hmem
      have hidx1 : (((i + (j : ℤ) + (m : ℤ)).toNat : ℕ) : ℤ) = i + (j : ℤ) + (m : ℤ) := by omega
      have hidx2 : i + (j : ℤ) + (m : ℤ) - (m : ℤ) = i + (j : ℤ) := by omega
      rw [hidx1, hidx2] at hmem
      have hcast : i + ((j + m : ℕ) : ℤ) = i + (j : ℤ) + (m : ℤ) := by push_cast; ring
      rw [hcast]
      exact hmem.symm
    have hsplit_sum : ∀ w : Fin N → Bool,
        birkhoffSum fullShiftMap ψ n (x_of w) ≤
          birkhoffSum fullShiftMap ψ N (y_of w) + 2 * (m : ℝ) * M := by
      intro w
      have hdecomp : birkhoffSum fullShiftMap ψ N (y_of w) =
          birkhoffSum fullShiftMap ψ m (y_of w) +
            (birkhoffSum fullShiftMap ψ n (x_of w) +
              birkhoffSum fullShiftMap ψ m ((fullShiftMap^[m + n]) (y_of w))) := by
        have hN_eq : N = m + (n + m) := by omega
        rw [hN_eq, birkhoffSum_add_right_apply, birkhoffSum_add_right_apply]
        dsimp only [x_of]
        rw [← Function.iterate_add_apply, Nat.add_comm n m]
      have hb1 : -((m : ℝ) * M) ≤ birkhoffSum fullShiftMap ψ m (y_of w) := by
        have hle : ∀ k : ℕ, |birkhoffSum fullShiftMap ψ k (y_of w)| ≤ (k : ℝ) * M := by
          intro k; induction k with
          | zero => simp [birkhoffSum]
          | succ k ihk =>
            rw [birkhoffSum_succ]
            simp only [Pi.add_apply, Function.comp_apply]
            have htri := (abs_add_le _ _).trans
              (add_le_add ihk (hM ((fullShiftMap^[k]) (y_of w))))
            have hcast : ((k + 1 : ℕ) : ℝ) * M = (k : ℝ) * M + M := by push_cast; ring
            linarith
        linarith [neg_abs_le (birkhoffSum fullShiftMap ψ m (y_of w)), hle m]
      have hb2 : -((m : ℝ) * M) ≤
          birkhoffSum fullShiftMap ψ m ((fullShiftMap^[m + n]) (y_of w)) := by
        have hle : ∀ k : ℕ, |birkhoffSum fullShiftMap ψ k ((fullShiftMap^[m + n]) (y_of w))| ≤
            (k : ℝ) * M := by
          intro k; induction k with
          | zero => simp [birkhoffSum]
          | succ k ihk =>
            rw [birkhoffSum_succ]
            simp only [Pi.add_apply, Function.comp_apply]
            have htri := (abs_add_le _ _).trans
              (add_le_add ihk (hM ((fullShiftMap^[k]) ((fullShiftMap^[m + n]) (y_of w)))))
            have hcast : ((k + 1 : ℕ) : ℝ) * M = (k : ℝ) * M + M := by push_cast; ring
            linarith
        linarith [neg_abs_le (birkhoffSum fullShiftMap ψ m ((fullShiftMap^[m + n]) (y_of w))),
          hle m]
      linarith
    have hsum_s : ∑ x ∈ s, Real.exp (birkhoffSum fullShiftMap ψ n x) ≤
        K * Real.exp ((n : ℝ) * r) := by
      calc ∑ x ∈ s, Real.exp (birkhoffSum fullShiftMap ψ n x)
          ≤ ∑ w : Fin N → Bool, Real.exp (birkhoffSum fullShiftMap ψ n (x_of w)) := by
            dsimp only [s]
            exact Finset.sum_image_le_of_nonneg fun _ _ ↦ (Real.exp_pos _).le
        _ ≤ ∑ w : Fin N → Bool,
              Real.exp (birkhoffSum fullShiftMap ψ N (y_of w) + 2 * (m : ℝ) * M) :=
            Finset.sum_le_sum fun w _ ↦ Real.exp_le_exp.mpr (hsplit_sum w)
        _ = Real.exp (2 * (m : ℝ) * M) *
              ∑ w : Fin N → Bool, Real.exp (birkhoffSum fullShiftMap ψ N (y_of w)) := by
            simp_rw [Real.exp_add, mul_comm _ (Real.exp (2 * (m : ℝ) * M)), ← Finset.mul_sum]
        _ ≤ Real.exp (2 * (m : ℝ) * M) * (C * Real.exp ((N : ℝ) * r)) :=
            mul_le_mul_of_nonneg_left hsum_N (Real.exp_pos _).le
        _ = K * Real.exp ((n : ℝ) * r) := by
            dsimp only [K, N]
            have hN_cast : ((n + 2 * m : ℕ) : ℝ) * r = (n : ℝ) * r + 2 * (m : ℝ) * r := by
              push_cast; ring
            rw [hN_cast, Real.exp_add, Real.exp_add]
            ring
    have hexp_le : K * Real.exp ((n : ℝ) * r) ≤ Real.exp (β * (n : ℝ)) := by
      have hKn : Real.log K ≤ (β - r) * (n : ℝ) := by
        have hle : Real.log K / (β - r) ≤ (n : ℝ) :=
          hN₀.trans (by exact_mod_cast le_trans (le_max_left _ _) hn)
        linarith [(div_le_iff₀ hgap).mp hle]
      calc K * Real.exp ((n : ℝ) * r)
          = Real.exp (Real.log K + (n : ℝ) * r) := by
            rw [Real.exp_add, Real.exp_log hK_pos]
        _ ≤ Real.exp (β * (n : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    rw [← EReal.coe_natCast, ← EReal.coe_mul, EReal.exp_coe]
    calc Dynamics.spanPartitionSum fullShiftMap ψ Set.univ U n
        ≤ ∑ x ∈ s, ENNReal.ofReal (Real.exp (birkhoffSum fullShiftMap ψ n x)) :=
          Dynamics.spanPartitionSum_le_of_isDynSpanningOf hs_span
      _ = ENNReal.ofReal (∑ x ∈ s, Real.exp (birkhoffSum fullShiftMap ψ n x)) :=
          (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ (Real.exp_pos _).le).symm
      _ ≤ ENNReal.ofReal (Real.exp (β * (n : ℝ))) :=
          ENNReal.ofReal_le_ofReal (hsum_s.trans hexp_le)

/-! ### 3. Lemma `\label{lemma1}` and Lemma `\label{lemma2}` -/

/-- **Lemma 5.6 (`\label{lemma1}`)**: Let $\eta$ be an ergodic $\sigma$-invariant Borel
probability measure on $(Z, \sigma)$ and let $\psi : Z \to \mathbb{R}$ be continuous. For every
$\varepsilon > 0$ there exists $N \in \mathbb{N}$ such that for all $n \ge N$ and any collection
$S$ of $n$-cylinders with $\sum_{W \in S} \eta([W]_Z) \ge 1/2$,
$$\frac{1}{n} \log \left(\sum_{W \in S} e^{S_n\psi(z_W)}\right) >
  h_\eta(\sigma) + \int \psi \, d\eta - \varepsilon$$
for any choice of representatives $z_W \in [W]_Z$. -/
theorem exists_nat_lt_inv_mul_log_sum_cyl {η : Measure FullShiftSpace}
    [IsProbabilityMeasure η] (herg : Ergodic fullShiftMap η)
    {ψ : FullShiftSpace → ℝ} (hψ : Continuous ψ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (S : Finset (Fin n → Bool))
      (z_of : (Fin n → Bool) → FullShiftSpace),
      (1 : ℝ) / 2 ≤ ∑ w ∈ S, η.real (wordCyl (List.ofFn w)) →
      (∀ w ∈ S, z_of w ∈ wordCyl (List.ofFn w)) →
      (kolmogorovSinaiEntropy fullShiftMap η).toReal + ∫ z, ψ z ∂η - ε <
        (1 / (n : ℝ)) *
          Real.log (∑ w ∈ S, Real.exp (birkhoffSum fullShiftMap ψ n (z_of w))) := by
  let h := (kolmogorovSinaiEntropy fullShiftMap η).toReal
  let I := ∫ z, ψ z ∂η
  obtain ⟨N₁, hN₁⟩ := weak_birkhoff_ergodic herg
    (hψ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace ψ))
    (by linarith : 0 < ε / 6) (by norm_num : (0 : ℝ) < 1 / 8)
  obtain ⟨m₀, hosc_m₀⟩ := exists_window_osc_le hψ (by linarith : 0 < ε / 12)
  obtain ⟨M, hM0, hM⟩ := exists_bound_abs_continuous ψ hψ
  obtain ⟨N₂_raw, hN₂_raw⟩ := exists_nat_ge (48 * (m₀ : ℝ) * M / ε)
  let N₂ := max N₂_raw 1
  obtain ⟨N₃, hN₃⟩ := weak_shannon_mcmillan_breiman_fullShift herg
    (by linarith : 0 < ε / 3) (by norm_num : (0 : ℝ) < 1 / 8)
  obtain ⟨N₄_raw, hN₄_raw⟩ := exists_nat_ge (Real.log 8 / (ε / 3))
  let N₄ := max N₄_raw 1
  refine ⟨max (max N₁ N₂) (max N₃ N₄), fun n hn S z_of hS_half hz_mem ↦ ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn3 : N₃ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn4 : N₄ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn_ge1 : 1 ≤ n := le_trans (le_max_right _ _) hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_ge1
  have hdist_cyl : ∀ (w : Fin n → Bool) {z₁ z₂ : FullShiftSpace},
      z₁ ∈ wordCyl (List.ofFn w) → z₂ ∈ wordCyl (List.ofFn w) →
      |birkhoffSum fullShiftMap ψ n z₁ - birkhoffSum fullShiftMap ψ n z₂| ≤
        (n : ℝ) * (ε / 6) := by
    intro w z₁ z₂ hz₁ hz₂
    have hagree0 : ∀ k : ℕ, k < n → z₁ (k : ℤ) = z₂ (k : ℤ) := fun k hk ↦
      (hz₁ k (by simpa using hk)).trans (hz₂ k (by simpa using hk)).symm
    have hterm_le : ∀ j : ℕ, j < n →
        |ψ ((fullShiftMap^[j]) z₁) - ψ ((fullShiftMap^[j]) z₂)| ≤
          if m₀ ≤ j ∧ j + m₀ < n then ε / 12 else 2 * M := by
      intro j hj
      split_ifs with hmid
      · refine hosc_m₀ _ _ fun i hi ↦ ?_
        rw [fullShiftMap_iterate_apply, fullShiftMap_iterate_apply]
        have hij_nn : 0 ≤ i + (j : ℤ) := by
          have := abs_le.mp hi
          omega
        have hk_lt : (i + (j : ℤ)).toNat < n := by
          have := abs_le.mp hi
          omega
        have hk_eq : (((i + (j : ℤ)).toNat : ℕ) : ℤ) = i + (j : ℤ) := by omega
        have h1 := hagree0 (i + (j : ℤ)).toNat hk_lt
        rwa [hk_eq] at h1
      · calc |ψ ((fullShiftMap^[j]) z₁) - ψ ((fullShiftMap^[j]) z₂)|
            ≤ |ψ ((fullShiftMap^[j]) z₁)| + |ψ ((fullShiftMap^[j]) z₂)| :=
              abs_sub _ _
          _ ≤ M + M := add_le_add (hM _) (hM _)
          _ = 2 * M := by ring
    have hsum_tri : |birkhoffSum fullShiftMap ψ n z₁ - birkhoffSum fullShiftMap ψ n z₂| ≤
        ∑ j ∈ Finset.range n,
          |ψ ((fullShiftMap^[j]) z₁) - ψ ((fullShiftMap^[j]) z₂)| := by
      simp only [birkhoffSum, ← Finset.sum_sub_distrib]
      exact Finset.abs_sum_le_sum_abs _ _
    let bdry := (Finset.range n).filter fun j ↦ ¬(m₀ ≤ j ∧ j + m₀ < n)
    have hbdry_card : bdry.card ≤ 2 * m₀ := by
      have hsub : bdry ⊆ Finset.range m₀ ∪ (Finset.Ico (n - m₀) n) := by
        intro j hj
        rw [Finset.mem_filter, Finset.mem_range] at hj
        rw [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
        by_cases hj_lo : j < m₀
        · exact Or.inl hj_lo
        · exact Or.inr ⟨by omega, hj.1⟩
      calc bdry.card ≤ (Finset.range m₀ ∪ Finset.Ico (n - m₀) n).card :=
            Finset.card_le_card hsub
        _ ≤ (Finset.range m₀).card + (Finset.Ico (n - m₀) n).card :=
            Finset.card_union_le _ _
        _ ≤ m₀ + m₀ := by simp; omega
        _ = 2 * m₀ := by ring
    have hsum_bound : ∑ j ∈ Finset.range n,
        (if m₀ ≤ j ∧ j + m₀ < n then ε / 12 else 2 * M) ≤
        (n : ℝ) * (ε / 12) + (bdry.card : ℝ) * (2 * M) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range n) (fun j ↦ m₀ ≤ j ∧ j + m₀ < n)]
      have h1 : ∑ j ∈ (Finset.range n).filter (fun j ↦ m₀ ≤ j ∧ j + m₀ < n),
          (if m₀ ≤ j ∧ j + m₀ < n then ε / 12 else 2 * M) ≤ (n : ℝ) * (ε / 12) := by
        calc ∑ j ∈ (Finset.range n).filter (fun j ↦ m₀ ≤ j ∧ j + m₀ < n),
              (if m₀ ≤ j ∧ j + m₀ < n then ε / 12 else 2 * M)
            = ∑ _ ∈ (Finset.range n).filter (fun j ↦ m₀ ≤ j ∧ j + m₀ < n), (ε / 12) :=
              Finset.sum_congr rfl fun j hj ↦ by
                split_ifs with h
                · rfl
                · exact False.elim (h (Finset.mem_filter.mp hj).2)
          _ ≤ ((Finset.range n).card : ℝ) * (ε / 12) := by
              rw [Finset.sum_const, _root_.nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right
                (by exact_mod_cast Finset.card_filter_le _ _) (by linarith)
          _ = (n : ℝ) * (ε / 12) := by simp
      have h2 : ∑ j ∈ bdry, (if m₀ ≤ j ∧ j + m₀ < n then ε / 12 else 2 * M) =
          (bdry.card : ℝ) * (2 * M) := by
        rw [Finset.sum_congr rfl fun j hj ↦ by
          split_ifs with h
          · exact False.elim ((Finset.mem_filter.mp hj).2 h)
          · rfl,
          Finset.sum_const, _root_.nsmul_eq_mul]
      linarith
    have hbdry_eps : (bdry.card : ℝ) * (2 * M) ≤ (n : ℝ) * (ε / 12) := by
      have hc : (bdry.card : ℝ) ≤ 2 * (m₀ : ℝ) := by exact_mod_cast hbdry_card
      have hmM : 0 ≤ (m₀ : ℝ) * M := mul_nonneg (Nat.cast_nonneg _) hM0
      have h1 : (bdry.card : ℝ) * (2 * M) ≤ 4 * ((m₀ : ℝ) * M) := by
        calc (bdry.card : ℝ) * (2 * M) ≤ (2 * (m₀ : ℝ)) * (2 * M) :=
              mul_le_mul_of_nonneg_right hc (by linarith)
          _ = 4 * ((m₀ : ℝ) * M) := by ring
      have h2 : 48 * ((m₀ : ℝ) * M) / ε ≤ (n : ℝ) := by
        have hn_ge_raw : (N₂_raw : ℝ) ≤ (n : ℝ) :=
          Nat.cast_le.mpr (le_trans (le_max_left _ _) hn2)
        have hraw : 48 * (m₀ : ℝ) * M / ε ≤ (n : ℝ) := hN₂_raw.trans hn_ge_raw
        linarith [show 48 * ((m₀ : ℝ) * M) / ε = 48 * (m₀ : ℝ) * M / ε by ring]
      have h3 : 48 * ((m₀ : ℝ) * M) ≤ (n : ℝ) * ε := (div_le_iff₀ hε).mp h2
      have h12 : 12 * ((n : ℝ) * (ε / 12)) = (n : ℝ) * ε := by ring
      linarith
    calc |birkhoffSum fullShiftMap ψ n z₁ - birkhoffSum fullShiftMap ψ n z₂|
        ≤ ∑ j ∈ Finset.range n,
            |ψ ((fullShiftMap^[j]) z₁) - ψ ((fullShiftMap^[j]) z₂)| := hsum_tri
      _ ≤ ∑ j ∈ Finset.range n,
            (if m₀ ≤ j ∧ j + m₀ < n then ε / 12 else 2 * M) :=
          Finset.sum_le_sum fun j hj ↦ hterm_le j (Finset.mem_range.mp hj)
      _ ≤ (n : ℝ) * (ε / 6) := by linarith
  let G₁ : Set FullShiftSpace :=
    {z : FullShiftSpace | |birkhoffAverage ℝ fullShiftMap ψ n z - I| < ε / 6}
  let G₃ : Set FullShiftSpace :=
    {z : FullShiftSpace | η.real (wordCyl (prefixWord n z)) ∈
      Set.Icc (Real.exp (-(n : ℝ) * (h + ε / 3))) (Real.exp (-(n : ℝ) * (h - ε / 3)))}
  have hG₁_gt : ENNReal.ofReal (1 - 1 / 8) < η G₁ := hN₁ n hn1
  have hG₃_gt : ENNReal.ofReal (1 - 1 / 8) < η G₃ := hN₃ n hn3
  have hG₁_meas : MeasurableSet G₁ := by
    have hcont : Continuous fun z : FullShiftSpace ↦
        |birkhoffAverage ℝ fullShiftMap ψ n z - I| := by
      refine Continuous.abs (Continuous.sub ?_ continuous_const)
      have hbirk_cont : ∀ k : ℕ, Continuous (birkhoffSum fullShiftMap ψ k) := by
        intro k; induction k with
        | zero =>
          have h0 : birkhoffSum fullShiftMap ψ 0 = fun _ ↦ 0 := funext fun _ ↦ by simp [birkhoffSum]
          rw [h0]
          exact continuous_const
        | succ k ihk =>
          have hstep : birkhoffSum fullShiftMap ψ (k + 1) =
              fun z ↦ birkhoffSum fullShiftMap ψ k z + ψ ((fullShiftMap^[k]) z) :=
            funext fun z ↦ congrFun (birkhoffSum_succ _ _ _) z
          rw [hstep]
          exact ihk.add (hψ.comp (fullShiftMap.continuous.iterate k))
      have havg_eq : birkhoffAverage ℝ fullShiftMap ψ n =
          fun z ↦ (n : ℝ)⁻¹ * birkhoffSum fullShiftMap ψ n z := by
        ext z; simp [birkhoffAverage, smul_eq_mul]
      rw [havg_eq]
      exact continuous_const.mul (hbirk_cont n)
    exact isOpen_lt hcont continuous_const |>.measurableSet
  have hG₃_meas : MeasurableSet G₃ := by
    have hmeas_fn : Measurable fun z : FullShiftSpace ↦ η.real (wordCyl (prefixWord n z)) := by
      have heq : (fun z : FullShiftSpace ↦ η.real (wordCyl (prefixWord n z))) =
          fun z ↦ ∑ w : Fin n → Bool,
            (wordCyl (List.ofFn w)).indicator (fun _ ↦ η.real (wordCyl (List.ofFn w))) z := by
        ext z
        let wz : Fin n → Bool := fun i ↦ z (i.1 : ℤ)
        rw [Finset.sum_eq_single wz]
        · have hmem : z ∈ wordCyl (List.ofFn wz) := fun i hi ↦ by
            simp only [List.length_ofFn] at hi; simp [wz]
          have hpref : prefixWord n z = List.ofFn wz := by
            apply List.ext_getElem <;> simp [prefixWord_def, wz]
          rw [Set.indicator_of_mem hmem, hpref]
        · intro w _ hne
          have hnot : z ∉ wordCyl (List.ofFn w) := fun hm ↦ hne <| funext fun i ↦ by
            have h1 := hm i.1 (by simp); simpa [wz] using h1.symm
          rw [Set.indicator_of_notMem hnot]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ wz))
      rw [heq]
      exact Finset.measurable_sum _ fun w _ ↦
        measurable_const.indicator (measurableSet_wordCyl _)
    exact hmeas_fn measurableSet_Icc
  have hcompl_lt : η.real (G₁ ∩ G₃)ᶜ ≤ 1 / 4 := by
    have h1 : η G₁ᶜ ≤ ENNReal.ofReal (1 / 8) := by
      rw [prob_compl_eq_one_sub hG₁_meas]
      have hle : 1 - η G₁ ≤ 1 - ENNReal.ofReal (1 - 1 / 8) := tsub_le_tsub_left hG₁_gt.le 1
      have heq : (1 : ℝ≥0∞) - ENNReal.ofReal (1 - 1 / 8) = ENNReal.ofReal (1 / 8) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by norm_num)]
        norm_num
      exact hle.trans_eq heq
    have h3 : η G₃ᶜ ≤ ENNReal.ofReal (1 / 8) := by
      rw [prob_compl_eq_one_sub hG₃_meas]
      have hle : 1 - η G₃ ≤ 1 - ENNReal.ofReal (1 - 1 / 8) := tsub_le_tsub_left hG₃_gt.le 1
      have heq : (1 : ℝ≥0∞) - ENNReal.ofReal (1 - 1 / 8) = ENNReal.ofReal (1 / 8) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by norm_num)]
        norm_num
      exact hle.trans_eq heq
    have hunion : η (G₁ ∩ G₃)ᶜ ≤ ENNReal.ofReal (1 / 4) := by
      rw [Set.compl_inter]
      calc η (G₁ᶜ ∪ G₃ᶜ) ≤ η G₁ᶜ + η G₃ᶜ := measure_union_le _ _
        _ ≤ ENNReal.ofReal (1 / 8) + ENNReal.ofReal (1 / 8) := add_le_add h1 h3
        _ = ENNReal.ofReal (1 / 4) := by
            rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
            norm_num
    exact (ENNReal.toReal_mono (ENNReal.ofReal_ne_top) hunion).trans_eq (by norm_num)
  let goodPred : (Fin n → Bool) → Prop := fun w ↦
    (∃ z ∈ wordCyl (List.ofFn w), z ∈ G₁) ∧
      η.real (wordCyl (List.ofFn w)) ∈
        Set.Icc (Real.exp (-(n : ℝ) * (h + ε / 3))) (Real.exp (-(n : ℝ) * (h - ε / 3)))
  classical
  let S' := S.filter goodPred
  have hbad_sub : (⋃ w ∈ S.filter (fun w ↦ ¬goodPred w), wordCyl (List.ofFn w)) ⊆ (G₁ ∩ G₃)ᶜ := by
    intro z hz
    simp only [Set.mem_iUnion, Finset.mem_filter] at hz
    rcases hz with ⟨w, ⟨_, hnot⟩, hzw⟩
    rw [Set.mem_compl_iff, Set.mem_inter_iff]
    rintro ⟨hzG₁, hzG₃⟩
    apply hnot
    have hpref : prefixWord n z = List.ofFn w := by
      apply List.ext_getElem
      · simp [prefixWord_def]
      · intro i hi _
        simp only [length_prefixWord, List.getElem_ofFn] at hi ⊢
        have h1 := hzw i (by simpa using hi)
        simpa [prefixWord_getElem] using h1
    dsimp only [G₃] at hzG₃
    rw [Set.mem_ofPred_eq, hpref] at hzG₃
    exact ⟨⟨z, hzw, hzG₁⟩, hzG₃⟩
  have hdisj_word : ∀ s₀ : Finset (Fin n → Bool),
      (s₀ : Set (Fin n → Bool)).PairwiseDisjoint (fun w ↦ wordCyl (List.ofFn w)) := by
    intro s₀ w₁ _ w₂ _ hne
    refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    apply hne; ext i
    have h1 := hz₁ i.1 (by simp); simp only [List.getElem_ofFn] at h1
    have h2 := hz₂ i.1 (by simp); simp only [List.getElem_ofFn] at h2
    exact h1.symm.trans h2
  have hbad_meas :
      ∑ w ∈ S.filter (fun w ↦ ¬goodPred w), η.real (wordCyl (List.ofFn w)) ≤ 1 / 4 := by
    have hmeas_union : η (⋃ w ∈ S.filter (fun w ↦ ¬goodPred w), wordCyl (List.ofFn w)) ≤
        η (G₁ ∩ G₃)ᶜ := measure_mono hbad_sub
    rw [measure_biUnion_finset (hdisj_word _) (fun _ _ ↦ measurableSet_wordCyl _)] at hmeas_union
    have hreal := ENNReal.toReal_mono (measure_ne_top η _) hmeas_union
    rw [ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top η _)] at hreal
    exact hreal.trans hcompl_lt
  have hS'_meas : (1 : ℝ) / 4 ≤ ∑ w ∈ S', η.real (wordCyl (List.ofFn w)) := by
    have hsplit := Finset.sum_filter_add_sum_filter_not S goodPred
      (fun w ↦ η.real (wordCyl (List.ofFn w)))
    linarith
  have hS'_card : (1 / 4) * Real.exp ((n : ℝ) * (h - ε / 3)) ≤ (S'.card : ℝ) := by
    have hsum_ub : ∑ w ∈ S', η.real (wordCyl (List.ofFn w)) ≤
        (S'.card : ℝ) * Real.exp (-(n : ℝ) * (h - ε / 3)) := by
      calc ∑ w ∈ S', η.real (wordCyl (List.ofFn w))
          ≤ ∑ _ ∈ S', Real.exp (-(n : ℝ) * (h - ε / 3)) :=
            Finset.sum_le_sum fun w hw ↦ ((Finset.mem_filter.mp hw).2.2).2
        _ = (S'.card : ℝ) * Real.exp (-(n : ℝ) * (h - ε / 3)) := by
            rw [Finset.sum_const, _root_.nsmul_eq_mul]
    have hmul := mul_le_mul_of_nonneg_right (hS'_meas.trans hsum_ub)
      (Real.exp_pos ((n : ℝ) * (h - ε / 3))).le
    have hcancel : Real.exp (-(n : ℝ) * (h - ε / 3)) * Real.exp ((n : ℝ) * (h - ε / 3)) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    linarith [show (S'.card : ℝ) * Real.exp (-(n : ℝ) * (h - ε / 3)) *
      Real.exp ((n : ℝ) * (h - ε / 3)) = (S'.card : ℝ) by
        rw [mul_assoc, hcancel, mul_one]]
  have hS'_birk : ∀ w ∈ S',
      (n : ℝ) * (I - ε / 3) ≤ birkhoffSum fullShiftMap ψ n (z_of w) := by
    intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hwS, ⟨z₀, hz₀_cyl, hz₀_G₁⟩, _⟩
    change |birkhoffAverage ℝ fullShiftMap ψ n z₀ - I| < ε / 6 at hz₀_G₁
    have havg := abs_lt.mp hz₀_G₁
    have hsum_z₀ : (n : ℝ) * (I - ε / 6) < birkhoffSum fullShiftMap ψ n z₀ := by
      simp only [birkhoffAverage, smul_eq_mul, inv_mul_eq_div] at havg
      have hdiv : I - ε / 6 < birkhoffSum fullShiftMap ψ n z₀ / (n : ℝ) := by linarith [havg.1]
      have h1 := (lt_div_iff₀' hn_pos).mp hdiv
      linarith
    have hdiff := hdist_cyl w hz₀_cyl (hz_mem w hwS)
    have hdiff_le := (le_abs_self _).trans hdiff
    linarith
  have hsum_exp_gt : Real.exp ((n : ℝ) * (h + I - ε)) <
      ∑ w ∈ S, Real.exp (birkhoffSum fullShiftMap ψ n (z_of w)) := by
    have hlog4 : Real.log 4 < (n : ℝ) * (ε / 3) := by
      have hle : Real.log 8 / (ε / 3) ≤ (n : ℝ) :=
        hN₄_raw.trans (by exact_mod_cast le_trans (le_max_left _ _) hn4)
      have h8 : Real.log 8 ≤ (n : ℝ) * (ε / 3) := (div_le_iff₀ (by linarith)).mp hle
      have h48 : Real.log 4 < Real.log 8 := Real.log_lt_log (by norm_num) (by norm_num)
      linarith
    have hgt1 : Real.exp ((n : ℝ) * (h + I - ε)) <
        (1 / 4) * Real.exp ((n : ℝ) * (h + I - 2 * ε / 3)) := by
      rw [show (1 / 4 : ℝ) = Real.exp (-Real.log 4) by
        rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num, ← Real.exp_add]
      exact Real.exp_lt_exp.mpr (by linarith)
    calc Real.exp ((n : ℝ) * (h + I - ε))
        < (1 / 4) * Real.exp ((n : ℝ) * (h + I - 2 * ε / 3)) := hgt1
      _ = ((1 / 4) * Real.exp ((n : ℝ) * (h - ε / 3))) *
            Real.exp ((n : ℝ) * (I - ε / 3)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ (S'.card : ℝ) * Real.exp ((n : ℝ) * (I - ε / 3)) :=
          mul_le_mul_of_nonneg_right hS'_card (Real.exp_pos _).le
      _ = ∑ _ ∈ S', Real.exp ((n : ℝ) * (I - ε / 3)) := by
          rw [Finset.sum_const, _root_.nsmul_eq_mul]
      _ ≤ ∑ w ∈ S', Real.exp (birkhoffSum fullShiftMap ψ n (z_of w)) :=
          Finset.sum_le_sum fun w hw ↦ Real.exp_le_exp.mpr (hS'_birk w hw)
      _ ≤ ∑ w ∈ S, Real.exp (birkhoffSum fullShiftMap ψ n (z_of w)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ ↦ (Real.exp_pos _).le
  have hlog_gt := Real.log_lt_log (Real.exp_pos _) hsum_exp_gt
  rw [Real.log_exp] at hlog_gt
  have hmul_gt := mul_lt_mul_of_pos_left hlog_gt (one_div_pos.mpr hn_pos)
  have hcancel : (1 / (n : ℝ)) * ((n : ℝ) * (h + I - ε)) = h + I - ε := by
    field_simp [hn_pos.ne']
  linarith

/-- **Lemma 5.7 (`\label{lemma2}`)**: Let $\eta$ be an ergodic $\sigma$-invariant Borel
probability measure on $(Z, \sigma)$ and let $w \in \mathcal{L}(Z)$ satisfy $\eta([w]_Z) > 0$.
Setting $\gamma = \eta([w]_Z) / 2$, there exists $N \in \mathbb{N}$ such that for all $n \ge N$
there exists a finite collection $S \subseteq \mathcal{L}_n(Z)$ of $n$-words with
$\sum_{W \in S} \eta([W]_Z) > 1/2$ and
$$\sum_{i=0}^{n-|w|} \mathbf{1}_{[w]_Z}(\sigma^i z) > n\gamma$$
for every $W \in S$ and every $z \in [W]_Z$. -/
theorem exists_frequent_word_cylinders {η : Measure FullShiftSpace}
    [IsProbabilityMeasure η] (herg : Ergodic fullShiftMap η)
    (w : List Bool) (hw_pos : 0 < η (wordCyl w)) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ S : Finset (Fin n → Bool),
      (1 : ℝ) / 2 < ∑ W ∈ S, η.real (wordCyl (List.ofFn W)) ∧
      ∀ W ∈ S, ∀ z ∈ wordCyl (List.ofFn W),
        (n : ℝ) * (η.real (wordCyl w) / 2) <
          ∑ i ∈ Finset.range (n + 1 - w.length),
            (wordCyl w).indicator (fun _ ↦ (1 : ℝ)) ((fullShiftMap^[i]) z) := by
  by_cases hw_nil : w = []
  · subst hw_nil
    have huniv : wordCyl ([] : List Bool) = Set.univ := by ext z; simp
    refine ⟨1, fun n hn ↦ ⟨Finset.univ, ?_, fun W _ z _ ↦ ?_⟩⟩
    · have hdisj : (↑(Finset.univ : Finset (Fin n → Bool)) : Set (Fin n → Bool)).PairwiseDisjoint
          (fun W ↦ wordCyl (List.ofFn W)) := by
        intro W₁ _ W₂ _ hne
        refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
        apply hne; ext k
        have h1 := hz₁ k.1 (by simp); simp only [List.getElem_ofFn] at h1
        have h2 := hz₂ k.1 (by simp); simp only [List.getElem_ofFn] at h2
        exact h1.symm.trans h2
      have hunion : (⋃ W : Fin n → Bool, wordCyl (List.ofFn W)) = Set.univ := by
        ext z; simp only [Set.mem_iUnion, mem_wordCyl_iff, List.length_ofFn,
          List.getElem_ofFn, Set.mem_univ, iff_true]
        exact ⟨fun k : Fin n ↦ z (k.1 : ℤ), fun _ _ ↦ rfl⟩
      have hmeas1 : η (⋃ W ∈ (Finset.univ : Finset (Fin n → Bool)),
          wordCyl (List.ofFn W)) = 1 := by
        simp only [Finset.mem_univ, Set.iUnion_true, hunion, measure_univ]
      rw [measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_wordCyl _)] at hmeas1
      have hsum1 := congrArg ENNReal.toReal hmeas1
      rw [ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top η _), ENNReal.toReal_one] at hsum1
      simp only [Measure.real] at *
      linarith
    · rw [huniv, Measure.real, measure_univ, ENNReal.toReal_one, List.length_nil, Nat.sub_zero,
        Set.indicator_univ, Finset.sum_const, Finset.card_range, _root_.nsmul_eq_mul, mul_one]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      push_cast; linarith
  have hw_len_pos : 1 ≤ w.length :=
    Nat.pos_of_ne_zero fun h0 ↦ hw_nil (List.eq_nil_of_length_eq_zero h0)
  let γ : ℝ := η.real (wordCyl w) / 2
  have hγ_pos : 0 < γ := by
    dsimp only [γ]
    exact div_pos (ENNReal.toReal_pos hw_pos.ne' (measure_ne_top η _)) (by norm_num)
  let indW : FullShiftSpace → ℝ := (wordCyl w).indicator (fun _ ↦ (1 : ℝ))
  have hint_indW : ∫ z, indW z ∂η = 2 * γ := by
    dsimp only [indW, γ]
    rw [integral_indicator_const (1 : ℝ) (measurableSet_wordCyl w), smul_eq_mul, mul_one]
    ring
  obtain ⟨N₁, hN₁⟩ := weak_birkhoff_ergodic herg
    ((integrable_const (1 : ℝ)).indicator (measurableSet_wordCyl w))
    (by linarith : 0 < γ / 2) (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨N₂_raw, hN₂_raw⟩ := exists_nat_ge (2 * (w.length : ℝ) / γ)
  let N₂ := max N₂_raw (w.length + 1)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨L, hL_eq⟩ : ∃ L, w.length = L := ⟨w.length, rfl⟩
  dsimp only [N₂] at hn2
  rw [hL_eq] at hn2 hN₂_raw hw_len_pos ⊢
  have hw_le_n : L + 1 ≤ n := le_trans (le_max_right _ _) hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let goodPred : (Fin n → Bool) → Prop := fun W ↦
    ∀ z ∈ wordCyl (List.ofFn W),
      (n : ℝ) * γ < ∑ i ∈ Finset.range (n + 1 - L), indW ((fullShiftMap^[i]) z)
  classical
  let S := Finset.univ.filter goodPred
  have hcyl_const : ∀ (W : Fin n → Bool) {z₁ z₂ : FullShiftSpace},
      z₁ ∈ wordCyl (List.ofFn W) → z₂ ∈ wordCyl (List.ofFn W) →
      ∑ i ∈ Finset.range (n + 1 - L), indW ((fullShiftMap^[i]) z₁) =
        ∑ i ∈ Finset.range (n + 1 - L), indW ((fullShiftMap^[i]) z₂) := by
    intro W z₁ z₂ hz₁ hz₂
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_lt : i < n + 1 - L := Finset.mem_range.mp hi
    have hiff : (fullShiftMap^[i]) z₁ ∈ wordCyl w ↔ (fullShiftMap^[i]) z₂ ∈ wordCyl w := by
      simp only [mem_wordCyl_iff, fullShiftMap_iterate_apply]
      refine forall₂_congr fun k hk ↦ ?_
      have hkL : k < L := hL_eq ▸ hk
      have hik_lt : i + k < n := by omega
      have h1 := hz₁ (i + k) (by simpa using hik_lt)
      have h2 := hz₂ (i + k) (by simpa using hik_lt)
      have hcast : ((i + k : ℕ) : ℤ) = (k : ℤ) + (i : ℤ) := by push_cast; ring
      rw [hcast] at h1 h2
      rw [h1, h2]
    dsimp only [indW, Set.indicator]
    split_ifs with h1 h2 h2
    · rfl
    · exact False.elim (h2 (hiff.mp h1))
    · exact False.elim (h1 (hiff.mpr h2))
    · rfl
  let B : Set FullShiftSpace :=
    {z : FullShiftSpace | |birkhoffAverage ℝ fullShiftMap indW n z - ∫ x, indW x ∂η| < γ / 2}
  have hB_gt : ENNReal.ofReal (1 - 1 / 2) < η B := hN₁ n hn1
  have hB_sub : B ⊆ ⋃ W ∈ S, wordCyl (List.ofFn W) := by
    intro z hzB
    let Wz : Fin n → Bool := fun k ↦ z (k.1 : ℤ)
    have hz_Wz : z ∈ wordCyl (List.ofFn Wz) := fun k hk ↦ by
      simp only [List.length_ofFn] at hk; simp [Wz]
    refine Set.mem_iUnion₂.mpr ⟨Wz, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun z' hz' ↦ ?_⟩,
      hz_Wz⟩
    rw [← hcyl_const Wz hz_Wz hz']
    change |birkhoffAverage ℝ fullShiftMap indW n z - ∫ x, indW x ∂η| < γ / 2 at hzB
    have havg := abs_lt.mp hzB
    rw [hint_indW] at havg
    simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, inv_mul_eq_div] at havg
    have hsum_full : (n : ℝ) * (2 * γ - γ / 2) <
        ∑ i ∈ Finset.range n, indW ((fullShiftMap^[i]) z) := by
      have hdiv :
          2 * γ - γ / 2 < (∑ k ∈ Finset.range n, indW ((fullShiftMap^[k]) z)) / (n : ℝ) := by
        linarith [havg.1]
      have h1 := (lt_div_iff₀' hn_pos).mp hdiv
      linarith
    have hsub_le : n + 1 - L ≤ n := Nat.sub_le_of_le_add (by omega)
    have hrange_split : ∑ i ∈ Finset.range n, indW ((fullShiftMap^[i]) z) =
        ∑ i ∈ Finset.range (n + 1 - L), indW ((fullShiftMap^[i]) z) +
          ∑ i ∈ Finset.Ico (n + 1 - L) n, indW ((fullShiftMap^[i]) z) :=
      (Finset.sum_range_add_sum_Ico _ hsub_le).symm
    have htail_le : ∑ i ∈ Finset.Ico (n + 1 - L) n, indW ((fullShiftMap^[i]) z) ≤
        (L : ℝ) := by
      calc ∑ i ∈ Finset.Ico (n + 1 - L) n, indW ((fullShiftMap^[i]) z)
          ≤ ∑ _ ∈ Finset.Ico (n + 1 - L) n, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ by
              dsimp only [indW, Set.indicator]; split_ifs <;> norm_num
        _ = ((Finset.Ico (n + 1 - L) n).card : ℝ) := by simp
        _ ≤ (L : ℝ) := by
            rw [Nat.card_Ico]
            have hle1 : n - L ≤ n + 1 - L := Nat.sub_le_sub_right (Nat.le_succ n) L
            have hle2 : n ≤ L + (n + 1 - L) := by
              have := Nat.sub_add_cancel (by omega : L ≤ n)
              omega
            exact_mod_cast Nat.sub_le_iff_le_add.mpr hle2
    have hw_lt : (L : ℝ) ≤ (n : ℝ) * (γ / 2) := by
      have hle : 2 * (L : ℝ) / γ ≤ (n : ℝ) :=
        hN₂_raw.trans (Nat.cast_le.mpr (le_trans (le_max_left _ _) hn2))
      have h1 := (div_le_iff₀ hγ_pos).mp hle
      linarith
    linarith
  have hdisj : (S : Set (Fin n → Bool)).PairwiseDisjoint (fun W ↦ wordCyl (List.ofFn W)) := by
    intro W₁ _ W₂ _ hne
    refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    apply hne; ext k
    have h1 := hz₁ k.1 (by simp); simp only [List.getElem_ofFn] at h1
    have h2 := hz₂ k.1 (by simp); simp only [List.getElem_ofFn] at h2
    exact h1.symm.trans h2
  have hunion_gt : ENNReal.ofReal (1 / 2) < η (⋃ W ∈ S, wordCyl (List.ofFn W)) := by
    have hhalf : ENNReal.ofReal (1 - 1 / 2) = ENNReal.ofReal (1 / 2) := by norm_num
    rw [← hhalf]
    exact hB_gt.trans_le (measure_mono hB_sub)
  rw [measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_wordCyl _)] at hunion_gt
  refine ⟨S, ?_, fun W hW ↦ (Finset.mem_filter.mp hW).2⟩
  have hreal := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top
    (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top η _)).mpr hunion_gt
  rw [ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top η _),
    ENNReal.toReal_ofReal (by norm_num)] at hreal
  exact hreal

end Papers.arxiv_2601_19058
