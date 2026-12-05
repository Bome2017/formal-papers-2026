module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel A. Cardona, Adam Marton, "Revisiting
   $\mathfrak b$ and $\mathfrak d$ through Interval Structures", arXiv:2605.21215,
   https://arxiv.org/abs/2605.21215. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_21215/README.md.
-/

public import «Papers».arxiv_2605_21215.FixedThreshold
import PaperLib.SetTheory.Cardinal.ContinuumInvariants

/-!
# Measure-Theoretic Interval Relational Systems and Section 3 Hierarchy

This module formalizes the Lebesgue-measure interval relational systems
$\mathbf{M}_\iota^\varepsilon$ ($\varepsilon > 0$, $\iota \in \{\forall, \exists\}$) and the
Section 3 asymptotic hierarchy ($\mathbf{M}^{\vec{\varepsilon}}_\forall$,
$\mathbf{M}^{\mathrm{sum}}$) from Cardona and Marton, *Revisiting $\mathfrak{b}$ and
$\mathfrak{d}$ through Interval Structures* (`arXiv:2605.21215`).

## Main declarations

- Discrete-to-measure Tukey equivalences: `lemma_a106` ($\mathbf{M}_\forall^k \cong_T
  \mathbf{R}_\forall^k$), `lemma_mRelExists_tukeyEquiv_nat` ($\mathbf{M}_\exists^k \cong_T
  \mathbf{R}_\exists^k$).
- Scale invariance: `lemma_a110` ($\mathbf{M}_\forall^\varepsilon \cong_T
  \mathbf{M}_\forall^\delta$), `lemma_mRelExists_tukeyEquiv_pos`
  ($\mathbf{M}_\exists^\varepsilon \cong_T \mathbf{M}_\exists^\delta$).
- Cardinal invariants and Theorem D: `mRelForall_tukeyEquiv_rRelForall`,
  `exists_isRelUnbounded_mRelForall`, `exists_isRelDominating_mRelForall`, `corollary_a83`,
  `mRelExists_tukeyEquiv_rRelExists`, `exists_isRelUnbounded_mRelExists`,
  `exists_isRelDominating_mRelExists`, `corollary_a116`, `corollary_a116_literal_iff`,
  `corollary_a116_literal_false_of_lt`, `mainTheorem_six`.
- Section 3 hierarchy and ZFC disproof of the reversed inequality: `not_mSumRel`,
  `mSumRel_imp_mVanishingRel`, `mVanishingRel_imp_mRelForall`,
  `mRelForall_tukeyLe_mVanishingRel`, `mRelForall_tukeyLe_mSumRel`,
  `mSumRel_boundingNumber_eq_one`, `not_exists_isRelDominating_mSumRel`,
  `mSumRel_boundingNumber_le_mRelForall`, `not_mRelForall_boundingNumber_le_mSumRel`.

## Source correspondence

- `arXivCM2026.tex` (`arXiv:2605.21215`):
  - Section 1 (`\label{s0}`): Theorem `\ref{mthmsix}` (`mainTheorem_six`).
  - Section 2: Lemma `\ref{a106}`, existential analogue (`lemma_mRelExists_tukeyEquiv_nat`),
    Lemma `\ref{a110}`, existential analogue (`lemma_mRelExists_tukeyEquiv_pos`),
    Corollary `\ref{a83}`, Corollary `\ref{a116}` (repaired), and accompanying corollaries.
  - Section 3: relations $\vartriangleleft^{\vec{\varepsilon}}_\forall$ and
    $\vartriangleleft^{\mathrm{sum}}$, their implication chain, and cardinal invariant comparison.

## Formalization notes

- Corollary `\ref{a116}` prints $\mathfrak{b}(\mathbf{M}_\exists^\varepsilon) = \mathfrak{b}$ and
  $\mathfrak{d}(\mathbf{M}_\exists^\varepsilon) = \mathfrak{d}$, swapping $\mathfrak{b}$ and
  $\mathfrak{d}$ relative to Theorem `\ref{mthmsix}` and Corollary `\ref{a32}`; `corollary_a116`
  proves the repaired identities while `corollary_a116_literal_iff` and
  `corollary_a116_literal_false_of_lt` record the discrepancy.
- Section 3 states $\mathfrak{b}(\mathbf{M}_\forall^\varepsilon) \le
  \mathfrak{b}(\mathbf{M}^{\mathrm{sum}})$ and
  $\mathfrak{d}(\mathbf{M}^{\mathrm{sum}}) \le \mathfrak{d}(\mathbf{M}_\forall^\varepsilon)$,
  reversing the Tukey direction from the implication
  $f \vartriangleleft^{\mathrm{sum}} Y \implies f \vartriangleleft_\forall^\varepsilon Y$;
  moreover `mSumRel` is empty (`not_mSumRel`), so $\mathfrak{b}(\mathbf{M}^{\mathrm{sum}}) = 1$
  (`mSumRel_boundingNumber_eq_one`) and
  $\neg (\mathfrak{b}(\mathbf{M}_\forall^\varepsilon) \le \mathfrak{b}(\mathbf{M}^{\mathrm{sum}}))$
  holds in ZFC (`not_mRelForall_boundingNumber_le_mSumRel`).
-/

public section

open Filter Set MeasureTheory
open scoped Cardinal

namespace Papers.arxiv_2605_21215

/-! ### Helpers for discrete-to-measure Tukey equivalences -/

private def unitIntervalUnionSet (X : Set ℕ) : Set ℝ :=
  ⋃ j ∈ X, Set.Ico (j : ℝ) ((j + 1 : ℕ) : ℝ)

private lemma unitIntervalUnionSet_subset_Ici (X : Set ℕ) :
    unitIntervalUnionSet X ⊆ Set.Ici (0 : ℝ) := by
  intro x hx
  rcases Set.mem_iUnion₂.mp hx with ⟨j, _, hxj⟩
  exact le_trans (Nat.cast_nonneg j) hxj.1

private lemma volume_unitIntervalUnionSet_eq_top (X : InfiniteNat) :
    volume (unitIntervalUnionSet X.1) = ⊤ := by
  let I : ℕ → Set ℝ := fun i ↦ Set.Ico (enumInf X i : ℝ) ((enumInf X i + 1 : ℕ) : ℝ)
  have hsub : (⋃ i : ℕ, I i) ⊆ unitIntervalUnionSet X.1 := by
    intro x hx
    rcases Set.mem_iUnion.mp hx with ⟨i, hxi⟩
    exact Set.mem_iUnion₂.mpr ⟨enumInf X i, enumInf_mem X i, hxi⟩
  have hdisj : Pairwise (Function.onFun Disjoint I) := by
    intro i j hij
    dsimp only [Function.onFun]
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    rw [Set.disjoint_left]
    intro x hxi hxj
    have hle : enumInf X i + 1 ≤ enumInf X j := (strictMono_enumInf X hlt)
    have hleR : ((enumInf X i + 1 : ℕ) : ℝ) ≤ (enumInf X j : ℝ) := Nat.cast_le.mpr hle
    exact not_lt_of_ge (le_trans hleR hxj.1) hxi.2
  have hmeas : ∀ i : ℕ, MeasurableSet (I i) := fun _ ↦ measurableSet_Ico
  have hvol : volume (⋃ i : ℕ, I i) = ⊤ := by
    rw [measure_iUnion hdisj hmeas]
    have h1 : ∀ i : ℕ, volume (I i) = 1 := by
      intro i
      simp only [I, Real.volume_Ico, Nat.cast_add, Nat.cast_one, add_sub_cancel_left,
        ENNReal.ofReal_one]
    simp_rw [h1]
    exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
  exact top_le_iff.mp (hvol ▸ measure_mono hsub)

private def unitIntervalUnion (X : InfiniteNat) : InfiniteLebesguePos :=
  ⟨unitIntervalUnionSet X.1, unitIntervalUnionSet_subset_Ici X.1,
    volume_unitIntervalUnionSet_eq_top X⟩

private lemma ico_inter_unitIntervalUnionSet (a b : ℕ) (X : Set ℕ) :
    Set.Ico (a : ℝ) (b : ℝ) ∩ unitIntervalUnionSet X =
      ⋃ j ∈ Set.Ico a b ∩ X, Set.Ico (j : ℝ) ((j + 1 : ℕ) : ℝ) := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_Ico, unitIntervalUnionSet, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨⟨hax, hxb⟩, j, hjX, hjx, hxj⟩
    have haj : a ≤ j := by
      have hlt : (a : ℝ) < ((j + 1 : ℕ) : ℝ) := lt_of_le_of_lt hax hxj
      exact Nat.lt_succ_iff.mp (Nat.cast_lt.mp hlt)
    have hjb : j < b := Nat.cast_lt.mp (lt_of_le_of_lt hjx hxb)
    exact ⟨j, ⟨⟨haj, hjb⟩, hjX⟩, hjx, hxj⟩
  · rintro ⟨j, ⟨⟨haj, hjb⟩, hjX⟩, hjx, hxj⟩
    have hax : (a : ℝ) ≤ x := le_trans (Nat.cast_le.mpr haj) hjx
    have hxb : x < (b : ℝ) := lt_of_lt_of_le hxj (Nat.cast_le.mpr hjb)
    exact ⟨⟨hax, hxb⟩, j, hjX, hjx, hxj⟩

private lemma volume_ico_inter_unitIntervalUnion_le {a b k : ℕ} {X : InfiniteNat}
    (hk : (Set.Ico a b ∩ X.1).ncard ≤ k) :
    volume (Set.Ico (a : ℝ) (b : ℝ) ∩ (unitIntervalUnion X).1) ≤ ENNReal.ofReal (k : ℝ) := by
  change volume (Set.Ico (a : ℝ) (b : ℝ) ∩ unitIntervalUnionSet X.1) ≤ ENNReal.ofReal (k : ℝ)
  rw [ico_inter_unitIntervalUnionSet]
  have hfin : (Set.Ico a b ∩ X.1).Finite := (Set.finite_Ico a b).inter_of_left X.1
  let s : Finset ℕ := hfin.toFinset
  have hunion : (⋃ j ∈ Set.Ico a b ∩ X.1, Set.Ico (j : ℝ) ((j + 1 : ℕ) : ℝ)) =
      ⋃ j ∈ s, Set.Ico (j : ℝ) ((j + 1 : ℕ) : ℝ) := by
    ext x
    simp [s]
  rw [hunion]
  calc
    volume (⋃ j ∈ s, Set.Ico (j : ℝ) ((j + 1 : ℕ) : ℝ))
        ≤ ∑ j ∈ s, volume (Set.Ico (j : ℝ) ((j + 1 : ℕ) : ℝ)) := measure_biUnion_finset_le s _
    _ = ∑ _j ∈ s, (1 : ENNReal) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [Real.volume_Ico]
    _ = (s.card : ENNReal) := by simp
    _ = ((Set.Ico a b ∩ X.1).ncard : ENNReal) := by
        rw [Set.ncard_eq_toFinset_card _ hfin]
    _ ≤ (k : ENNReal) := Nat.cast_le.mpr hk
    _ = ENNReal.ofReal (k : ℝ) := by simp

private lemma exists_nat_two_le_volume_ico_inter (Y : InfiniteLebesguePos) (a : ℕ) :
    ∃ m : ℕ, (2 : ENNReal) ≤ volume (Set.Ico (a : ℝ) (m : ℝ) ∩ Y.1) := by
  have hsub : Y.1 ⊆ Set.Ico (0 : ℝ) (a : ℝ) ∪ (Set.Ici (a : ℝ) ∩ Y.1) := by
    intro x hx
    by_cases hxa : x < (a : ℝ)
    · exact Or.inl ⟨Y.2.1 hx, hxa⟩
    · exact Or.inr ⟨not_lt.mp hxa, hx⟩
  have htop_tail : volume (Set.Ici (a : ℝ) ∩ Y.1) = ⊤ := by
    by_contra hne
    have hlt : volume (Set.Ici (a : ℝ) ∩ Y.1) < ⊤ := lt_top_iff_ne_top.mpr hne
    have hhead : volume (Set.Ico (0 : ℝ) (a : ℝ)) < ⊤ := by
      rw [Real.volume_Ico]
      exact ENNReal.ofReal_lt_top
    have hle : volume Y.1 ≤
        volume (Set.Ico (0 : ℝ) (a : ℝ)) + volume (Set.Ici (a : ℝ) ∩ Y.1) :=
      (measure_mono hsub).trans (measure_union_le _ _)
    rw [Y.2.2] at hle
    exact not_lt_of_ge hle (ENNReal.add_lt_top.mpr ⟨hhead, hlt⟩)
  have hunion : Set.Ici (a : ℝ) ∩ Y.1 =
      ⋃ n : ℕ, (Set.Ico (a : ℝ) ((a + n : ℕ) : ℝ) ∩ Y.1) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_iUnion, Set.mem_Ico]
    constructor
    · rintro ⟨hax, hxY⟩
      obtain ⟨N, hN⟩ := exists_nat_gt x
      refine ⟨N, ⟨hax, lt_of_lt_of_le hN ?_⟩, hxY⟩
      exact Nat.cast_le.mpr (Nat.le_add_left N a)
    · rintro ⟨n, ⟨hax, _⟩, hxY⟩
      exact ⟨hax, hxY⟩
  have hmono : Monotone fun n : ℕ ↦ Set.Ico (a : ℝ) ((a + n : ℕ) : ℝ) ∩ Y.1 := by
    intro i j hij x hx
    exact ⟨⟨hx.1.1, lt_of_lt_of_le hx.1.2 (Nat.cast_le.mpr (Nat.add_le_add_left hij a))⟩, hx.2⟩
  have hsup : ⨆ n : ℕ, volume (Set.Ico (a : ℝ) ((a + n : ℕ) : ℝ) ∩ Y.1) = ⊤ := by
    rw [← hmono.measure_iUnion, ← hunion, htop_tail]
  have h2lt : (2 : ENNReal) < ⨆ n : ℕ, volume (Set.Ico (a : ℝ) ((a + n : ℕ) : ℝ) ∩ Y.1) := by
    rw [hsup]
    exact ENNReal.ofNat_lt_top
  obtain ⟨n, hn⟩ := lt_iSup_iff.mp h2lt
  exact ⟨a + n, le_of_lt hn⟩

private noncomputable def measureStepSeq (Y : InfiniteLebesguePos) : ℕ → ℕ
  | 0 => 0
  | j + 1 =>
    @Nat.find (fun m : ℕ ↦ (2 : ENNReal) ≤ volume (Set.Ico (measureStepSeq Y j : ℝ) (m : ℝ) ∩ Y.1))
      (Classical.decPred _) (exists_nat_two_le_volume_ico_inter Y (measureStepSeq Y j))

private lemma two_le_volume_ico_measureStepSeq (Y : InfiniteLebesguePos) (j : ℕ) :
    (2 : ENNReal) ≤
      volume (Set.Ico (measureStepSeq Y j : ℝ) (measureStepSeq Y (j + 1) : ℝ) ∩ Y.1) := by
  simpa only [measureStepSeq] using
    @Nat.find_spec
      (fun m : ℕ ↦ (2 : ENNReal) ≤ volume (Set.Ico (measureStepSeq Y j : ℝ) (m : ℝ) ∩ Y.1))
      (Classical.decPred _) (exists_nat_two_le_volume_ico_inter Y (measureStepSeq Y j))

private lemma strictMono_measureStepSeq (Y : InfiniteLebesguePos) :
    StrictMono (measureStepSeq Y) := by
  refine strictMono_nat_of_lt_succ fun j ↦ ?_
  by_contra hle
  have hle' : (measureStepSeq Y (j + 1) : ℝ) ≤ (measureStepSeq Y j : ℝ) :=
    Nat.cast_le.mpr (not_lt.mp hle)
  have hemp : Set.Ico (measureStepSeq Y j : ℝ) (measureStepSeq Y (j + 1) : ℝ) = ∅ :=
    Set.Ico_eq_empty_of_le hle'
  have h2 := two_le_volume_ico_measureStepSeq Y j
  rw [hemp, Set.empty_inter, measure_empty] at h2
  exact absurd h2 (by norm_num)

private noncomputable def measureStepSet (Y : InfiniteLebesguePos) : InfiniteNat :=
  ⟨Set.range (measureStepSeq Y),
    Set.infinite_range_of_injective (strictMono_measureStepSeq Y).injective⟩

private lemma two_mul_le_volume_ico_measureStepSeq (Y : InfiniteLebesguePos) (j₀ r : ℕ) :
    (2 * r : ENNReal) ≤
      volume (Set.Ico (measureStepSeq Y j₀ : ℝ) (measureStepSeq Y (j₀ + r) : ℝ) ∩ Y.1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    let y := measureStepSeq Y
    have hy := strictMono_measureStepSeq Y
    let S : Set ℝ := Set.Ico (y j₀ : ℝ) (y (j₀ + (r + 1)) : ℝ) ∩ Y.1
    let T : Set ℝ := Set.Ico (y j₀ : ℝ) (y (j₀ + r) : ℝ)
    have hadd : volume (S ∩ T) + volume (S \ T) = volume S :=
      measure_inter_add_sdiff S measurableSet_Ico
    have hST : S ∩ T = Set.Ico (y j₀ : ℝ) (y (j₀ + r) : ℝ) ∩ Y.1 := by
      ext x
      simp only [S, T, Set.mem_inter_iff, Set.mem_Ico]
      have hle : (y (j₀ + r) : ℝ) ≤ (y (j₀ + (r + 1)) : ℝ) :=
        Nat.cast_le.mpr (hy.monotone (by omega))
      constructor
      · rintro ⟨⟨_, hxY⟩, h1, h2⟩
        exact ⟨⟨h1, h2⟩, hxY⟩
      · rintro ⟨⟨h1, h2⟩, hxY⟩
        exact ⟨⟨⟨h1, lt_of_lt_of_le h2 hle⟩, hxY⟩, h1, h2⟩
    have hSdiffT : S \ T = Set.Ico (y (j₀ + r) : ℝ) (y (j₀ + (r + 1)) : ℝ) ∩ Y.1 := by
      ext x
      simp only [S, T, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_Ico]
      have hle : (y j₀ : ℝ) ≤ (y (j₀ + r) : ℝ) :=
        Nat.cast_le.mpr (hy.monotone (Nat.le_add_right j₀ r))
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, hxY⟩, hnot⟩
        have hge : (y (j₀ + r) : ℝ) ≤ x := by
          by_contra hlt
          exact hnot ⟨h1, lt_of_not_ge hlt⟩
        exact ⟨⟨hge, h2⟩, hxY⟩
      · rintro ⟨⟨h1, h2⟩, hxY⟩
        exact ⟨⟨⟨le_trans hle h1, h2⟩, hxY⟩, fun h ↦ not_lt_of_ge h1 h.2⟩
    have hstep : (2 : ENNReal) ≤ volume (S \ T) := by
      rw [hSdiffT]
      simpa only [Nat.add_assoc] using two_le_volume_ico_measureStepSeq Y (j₀ + r)
    calc
      (2 * ((r + 1 : ℕ) : ENNReal)) = (2 * (r : ENNReal)) + 2 := by
        push_cast
        ring
      _ ≤ volume (S ∩ T) + volume (S \ T) := add_le_add (hST ▸ ih) hstep
      _ = volume S := hadd

private lemma ncard_ico_inter_measureStepSet_le {a b k : ℕ} {Y : InfiniteLebesguePos}
    (hk : 1 ≤ k)
    (hvol : volume (Set.Ico (a : ℝ) (b : ℝ) ∩ Y.1) ≤ ENNReal.ofReal (k : ℝ)) :
    (Set.Ico a b ∩ (measureStepSet Y).1).ncard ≤ k := by
  classical
  by_contra hgt
  have hge : k + 1 ≤ (Set.Ico a b ∩ Set.range (measureStepSeq Y)).ncard := by
    change ¬ (Set.Ico a b ∩ Set.range (measureStepSeq Y)).ncard ≤ k at hgt
    omega
  have hne : (Set.Ico a b ∩ Set.range (measureStepSeq Y)).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by omega)
  have hex : ∃ j : ℕ, a ≤ measureStepSeq Y j := by
    obtain ⟨x, hxIco, j, rfl⟩ := hne
    exact ⟨j, hxIco.1⟩
  let j₀ : ℕ := Nat.find hex
  have hj₀ : a ≤ measureStepSeq Y j₀ := Nat.find_spec hex
  have hy := strictMono_measureStepSeq Y
  have hlt_b : measureStepSeq Y (j₀ + k) < b := by
    by_contra hnot
    have hle_b : b ≤ measureStepSeq Y (j₀ + k) := not_lt.mp hnot
    have hsub : Set.Ico a b ∩ Set.range (measureStepSeq Y) ⊆
        measureStepSeq Y '' Set.Ico j₀ (j₀ + k) := by
      rintro x ⟨⟨hax, hxb⟩, j, rfl⟩
      refine ⟨j, ⟨?_, ?_⟩, rfl⟩
      · by_contra hltj
        exact absurd hax (Nat.find_min hex (lt_of_not_ge hltj))
      · exact hy.lt_iff_lt.mp (lt_of_lt_of_le hxb hle_b)
    have hcard_le : (Set.Ico a b ∩ Set.range (measureStepSeq Y)).ncard ≤ k := by
      calc
        (Set.Ico a b ∩ Set.range (measureStepSeq Y)).ncard
            ≤ (measureStepSeq Y '' Set.Ico j₀ (j₀ + k)).ncard :=
              Set.ncard_le_ncard hsub ((Set.finite_Ico j₀ (j₀ + k)).image _)
        _ ≤ (Set.Ico j₀ (j₀ + k)).ncard := Set.ncard_image_le (Set.finite_Ico j₀ (j₀ + k))
        _ = (Finset.Ico j₀ (j₀ + k)).card := by
              rw [← Set.ncard_coe_finset, Finset.coe_Ico]
        _ = k := by simp
    omega
  have hsubIco : Set.Ico (measureStepSeq Y j₀ : ℝ) (measureStepSeq Y (j₀ + k) : ℝ) ∩ Y.1 ⊆
      Set.Ico (a : ℝ) (b : ℝ) ∩ Y.1 := by
    intro x hx
    exact ⟨⟨le_trans (Nat.cast_le.mpr hj₀) hx.1.1,
      lt_trans hx.1.2 (Nat.cast_lt.mpr hlt_b)⟩, hx.2⟩
  have h2k : (2 * k : ENNReal) ≤ (k : ENNReal) := by
    calc
      (2 * k : ENNReal)
          ≤ volume (Set.Ico (measureStepSeq Y j₀ : ℝ) (measureStepSeq Y (j₀ + k) : ℝ) ∩ Y.1) :=
            two_mul_le_volume_ico_measureStepSeq Y j₀ k
      _ ≤ volume (Set.Ico (a : ℝ) (b : ℝ) ∩ Y.1) := measure_mono hsubIco
      _ ≤ ENNReal.ofReal (k : ℝ) := hvol
      _ = (k : ENNReal) := by simp
  have h2k_nat : 2 * k ≤ k := by
    have hcast : ((2 * k : ℕ) : ENNReal) ≤ (k : ENNReal) := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using h2k
    exact Nat.cast_le.mp hcast
  omega

/-! ### Discrete-to-measure Tukey equivalences (Lemma `\ref{a106}` and existential analogue) -/

/-- Lemma `\ref{a106}`: for any $k \ge 1$, the universal Lebesgue-measure system
$\mathbf{M}_\forall^k$ is Tukey equivalent to $\mathbf{R}_\forall^k$. -/
theorem lemma_a106 {k : ℕ} (hk : 1 ≤ k) :
    SetTheory.RelTukeyEquiv (mRelForall (k : ℝ)) (rRelForall k) := by
  refine ⟨?_, ?_⟩
  · refine ⟨id, unitIntervalUnion, fun f X hrel ↦ ?_⟩
    exact hrel.mono fun n hn ↦ volume_ico_inter_unitIntervalUnion_le hn
  · refine ⟨id, measureStepSet, fun f Y hrel ↦ ?_⟩
    exact hrel.mono fun n hn ↦ ncard_ico_inter_measureStepSet_le hk hn

/-- Existential analogue of Lemma `\ref{a106}`: for any $k \ge 1$, the existential
Lebesgue-measure system $\mathbf{M}_\exists^k$ is Tukey equivalent to $\mathbf{R}_\exists^k$. -/
theorem lemma_mRelExists_tukeyEquiv_nat {k : ℕ} (hk : 1 ≤ k) :
    SetTheory.RelTukeyEquiv (mRelExists (k : ℝ)) (rRelExists k) := by
  refine ⟨?_, ?_⟩
  · refine ⟨id, unitIntervalUnion, fun f X hrel ↦ ?_⟩
    exact hrel.mono fun n hn ↦ volume_ico_inter_unitIntervalUnion_le hn
  · refine ⟨id, measureStepSet, fun f Y hrel ↦ ?_⟩
    exact hrel.mono fun n hn ↦ ncard_ico_inter_measureStepSet_le hk hn

/-! ### Scaling helpers and parameter invariance (Lemma `\ref{a110}` and existential analogue) -/

private def scaleStrictMonoNat (B : ℕ) (hB : 0 < B) (f : StrictMonoNat) : StrictMonoNat :=
  ⟨fun n ↦ B * f.1 n, fun _ _ hab ↦ Nat.mul_lt_mul_of_pos_left (f.2 hab) hB⟩

private def contractInfiniteLebesguePos (B : ℕ) (hB : 0 < B) (Y : InfiniteLebesguePos) :
    InfiniteLebesguePos := by
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  refine ⟨((B : ℝ) * ·) ⁻¹' Y.1, ?_, ?_⟩
  · intro x hx
    have hnonneg : 0 ≤ (B : ℝ) * x := Y.2.1 hx
    exact nonneg_of_mul_nonneg_right hnonneg hBpos
  · rw [Real.volume_preimage_mul_left hBpos.ne', abs_of_pos (inv_pos.mpr hBpos), Y.2.2]
    exact ENNReal.mul_top (ENNReal.ofReal_pos.mpr (inv_pos.mpr hBpos)).ne'

private lemma ico_inter_contract_eq {B a b : ℕ} (hB : 0 < B) (Y : Set ℝ) :
    Set.Ico (a : ℝ) (b : ℝ) ∩ (((B : ℝ) * ·) ⁻¹' Y) =
      ((B : ℝ) * ·) ⁻¹' (Set.Ico ((B * a : ℕ) : ℝ) ((B * b : ℕ) : ℝ) ∩ Y) := by
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  ext x
  simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_preimage, Nat.cast_mul]
  constructor
  · rintro ⟨⟨hax, hxb⟩, hy⟩
    exact ⟨⟨mul_le_mul_of_nonneg_left hax hBpos.le, mul_lt_mul_of_pos_left hxb hBpos⟩, hy⟩
  · rintro ⟨⟨h1, h2⟩, hy⟩
    exact ⟨⟨(mul_le_mul_iff_right₀ hBpos).mp h1, (mul_lt_mul_iff_right₀ hBpos).mp h2⟩, hy⟩

private lemma volume_ico_inter_contract_le {ε δ : ℝ} {B a b : ℕ} (hB : 0 < B)
    (hscale : δ ≤ ε * (B : ℝ)) {Y : InfiniteLebesguePos}
    (hvol : volume (Set.Ico ((B * a : ℕ) : ℝ) ((B * b : ℕ) : ℝ) ∩ Y.1) ≤ ENNReal.ofReal δ) :
    volume (Set.Ico (a : ℝ) (b : ℝ) ∩ (contractInfiniteLebesguePos B hB Y).1) ≤
      ENNReal.ofReal ε := by
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  change volume (Set.Ico (a : ℝ) (b : ℝ) ∩ (((B : ℝ) * ·) ⁻¹' Y.1)) ≤ ENNReal.ofReal ε
  rw [ico_inter_contract_eq hB Y.1, Real.volume_preimage_mul_left hBpos.ne',
    abs_of_pos (inv_pos.mpr hBpos)]
  calc
    ENNReal.ofReal (B : ℝ)⁻¹ * volume (Set.Ico ((B * a : ℕ) : ℝ) ((B * b : ℕ) : ℝ) ∩ Y.1)
        ≤ ENNReal.ofReal (B : ℝ)⁻¹ * ENNReal.ofReal δ :=
          mul_le_mul' le_rfl hvol
    _ = ENNReal.ofReal ((B : ℝ)⁻¹ * δ) :=
          (ENNReal.ofReal_mul (inv_nonneg.mpr hBpos.le)).symm
    _ ≤ ENNReal.ofReal ε := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [inv_mul_le_iff₀ hBpos]
          linarith

private lemma exists_nat_pos_le_mul {ε δ : ℝ} (hε : 0 < ε) :
    ∃ B : ℕ, 0 < B ∧ δ ≤ ε * (B : ℝ) := by
  obtain ⟨B₀, hB₀⟩ := exists_nat_gt (δ / ε)
  refine ⟨max B₀ 1, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right B₀ 1), ?_⟩
  have hle : δ / ε ≤ (max B₀ 1 : ℕ) :=
    le_trans (le_of_lt hB₀) (Nat.cast_le.mpr (le_max_left B₀ 1))
  have hmul := mul_le_mul_of_nonneg_left hle hε.le
  rwa [mul_div_cancel₀ δ hε.ne'] at hmul

private lemma mRelForall_tukeyLe_of_pos {ε δ : ℝ} (hε : 0 < ε) :
    SetTheory.RelTukeyLe (mRelForall ε) (mRelForall δ) := by
  obtain ⟨B, hB, hscale⟩ := exists_nat_pos_le_mul (δ := δ) hε
  refine ⟨scaleStrictMonoNat B hB, contractInfiniteLebesguePos B hB, fun f Y hrel ↦ ?_⟩
  exact hrel.mono fun n hn ↦ volume_ico_inter_contract_le hB hscale hn

private lemma mRelExists_tukeyLe_of_pos {ε δ : ℝ} (hε : 0 < ε) :
    SetTheory.RelTukeyLe (mRelExists ε) (mRelExists δ) := by
  obtain ⟨B, hB, hscale⟩ := exists_nat_pos_le_mul (δ := δ) hε
  refine ⟨scaleStrictMonoNat B hB, contractInfiniteLebesguePos B hB, fun f Y hrel ↦ ?_⟩
  exact hrel.mono fun n hn ↦ volume_ico_inter_contract_le hB hscale hn

/-- Lemma `\ref{a110}`: for any positive real numbers $\varepsilon, \delta > 0$,
$\mathbf{M}_\forall^\varepsilon \cong_T \mathbf{M}_\forall^\delta$. -/
theorem lemma_a110 {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    SetTheory.RelTukeyEquiv (mRelForall ε) (mRelForall δ) :=
  ⟨mRelForall_tukeyLe_of_pos hε, mRelForall_tukeyLe_of_pos hδ⟩

/-- Existential analogue of Lemma `\ref{a110}`: for any positive real numbers
$\varepsilon, \delta > 0$, $\mathbf{M}_\exists^\varepsilon \cong_T \mathbf{M}_\exists^\delta$. -/
theorem lemma_mRelExists_tukeyEquiv_pos {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    SetTheory.RelTukeyEquiv (mRelExists ε) (mRelExists δ) :=
  ⟨mRelExists_tukeyLe_of_pos hε, mRelExists_tukeyLe_of_pos hδ⟩

/-! ### Cardinal invariants of $\mathbf{M}_\iota^\varepsilon$ and Theorem D (`\ref{mthmsix}`) -/

/-- For any $\varepsilon > 0$ and $k \ge 1$,
$\mathbf{M}_\forall^\varepsilon \cong_T \mathbf{R}_\forall^k$. -/
theorem mRelForall_tukeyEquiv_rRelForall {ε : ℝ} {k : ℕ} (hε : 0 < ε) (hk : 1 ≤ k) :
    SetTheory.RelTukeyEquiv (mRelForall ε) (rRelForall k) :=
  (lemma_a110 hε (Nat.cast_pos.mpr hk)).trans (lemma_a106 hk)

/-- `mRelForall ε` admits an unbounded set for every $\varepsilon > 0$. -/
theorem exists_isRelUnbounded_mRelForall {ε : ℝ} (hε : 0 < ε) :
    ∃ F, SetTheory.IsRelUnbounded (mRelForall ε) F := by
  obtain ⟨ψMinus, _, hconn⟩ := (mRelForall_tukeyEquiv_rRelForall hε (k := 1) le_rfl).2
  obtain ⟨F, hF⟩ := exists_isRelUnbounded_rRelForall (k := 1) le_rfl
  exact ⟨ψMinus '' F, hconn.image_isRelUnbounded hF⟩

/-- `mRelForall ε` admits a dominating set for every $\varepsilon > 0$. -/
theorem exists_isRelDominating_mRelForall {ε : ℝ} (hε : 0 < ε) :
    ∃ D, SetTheory.IsRelDominating (mRelForall ε) D := by
  obtain ⟨_, ψPlus, hconn⟩ := (mRelForall_tukeyEquiv_rRelForall hε (k := 1) le_rfl).1
  obtain ⟨D, hD⟩ := exists_isRelDominating_rRelForall (k := 1) le_rfl
  exact ⟨ψPlus '' D, hconn.image_isRelDominating hD⟩

/-- Corollary `\ref{a83}`: for every $\varepsilon > 0$,
$\mathfrak{b}(\mathbf{M}_\forall^\varepsilon) = \mathfrak{b}$ and
$\mathfrak{d}(\mathbf{M}_\forall^\varepsilon) = \mathfrak{d}$. -/
theorem corollary_a83 {ε : ℝ} (hε : 0 < ε) :
    SetTheory.relBoundingNumber (mRelForall ε) = Cardinal.boundingNumber ∧
      SetTheory.relDominatingNumber (mRelForall ε) = Cardinal.dominatingNumber := by
  have heq := mRelForall_tukeyEquiv_rRelForall hε (k := 1) le_rfl
  have h1 := mainTheorem_one (k := 1) le_rfl
  exact ⟨(heq.relBoundingNumber_eq (exists_isRelUnbounded_mRelForall hε)
      (exists_isRelUnbounded_rRelForall (k := 1) le_rfl)).trans h1.1,
    (heq.relDominatingNumber_eq (exists_isRelDominating_mRelForall hε)
      (exists_isRelDominating_rRelForall (k := 1) le_rfl)).trans h1.2.1⟩

/-- For any $\varepsilon > 0$ and $k \ge 1$,
$\mathbf{M}_\exists^\varepsilon \cong_T \mathbf{R}_\exists^k$. -/
theorem mRelExists_tukeyEquiv_rRelExists {ε : ℝ} {k : ℕ} (hε : 0 < ε) (hk : 1 ≤ k) :
    SetTheory.RelTukeyEquiv (mRelExists ε) (rRelExists k) :=
  (lemma_mRelExists_tukeyEquiv_pos hε (Nat.cast_pos.mpr hk)).trans
    (lemma_mRelExists_tukeyEquiv_nat hk)

/-- `mRelExists ε` admits an unbounded set for every $\varepsilon > 0$. -/
theorem exists_isRelUnbounded_mRelExists {ε : ℝ} (hε : 0 < ε) :
    ∃ F, SetTheory.IsRelUnbounded (mRelExists ε) F := by
  obtain ⟨ψMinus, _, hconn⟩ := (mRelExists_tukeyEquiv_rRelExists hε (k := 1) le_rfl).2
  obtain ⟨F, hF⟩ := exists_isRelUnbounded_rRelExists 1
  exact ⟨ψMinus '' F, hconn.image_isRelUnbounded hF⟩

/-- `mRelExists ε` admits a dominating set for every $\varepsilon > 0$. -/
theorem exists_isRelDominating_mRelExists {ε : ℝ} (hε : 0 < ε) :
    ∃ D, SetTheory.IsRelDominating (mRelExists ε) D := by
  obtain ⟨_, ψPlus, hconn⟩ := (mRelExists_tukeyEquiv_rRelExists hε (k := 1) le_rfl).1
  obtain ⟨D, hD⟩ := exists_isRelDominating_rRelExists 1
  exact ⟨ψPlus '' D, hconn.image_isRelDominating hD⟩

/-- Repaired Corollary `\ref{a116}`: for every $\varepsilon > 0$,
$\mathfrak{b}(\mathbf{M}_\exists^\varepsilon) = \mathfrak{d}$ and
$\mathfrak{d}(\mathbf{M}_\exists^\varepsilon) = \mathfrak{b}$. -/
theorem corollary_a116 {ε : ℝ} (hε : 0 < ε) :
    SetTheory.relBoundingNumber (mRelExists ε) = Cardinal.dominatingNumber ∧
      SetTheory.relDominatingNumber (mRelExists ε) = Cardinal.boundingNumber := by
  have heq := mRelExists_tukeyEquiv_rRelExists hε (k := 1) le_rfl
  have h1 := corollary_a32 (k := 1) le_rfl
  exact ⟨(heq.relBoundingNumber_eq (exists_isRelUnbounded_mRelExists hε)
      (exists_isRelUnbounded_rRelExists 1)).trans h1.2,
    (heq.relDominatingNumber_eq (exists_isRelDominating_mRelExists hε)
      (exists_isRelDominating_rRelExists 1)).trans h1.1⟩

/-- The literal printed statement of Corollary `\ref{a116}` holds if and only if
$\mathfrak{b} = \mathfrak{d}$. -/
theorem corollary_a116_literal_iff {ε : ℝ} (hε : 0 < ε) :
    (SetTheory.relBoundingNumber (mRelExists ε) = Cardinal.boundingNumber ∧
        SetTheory.relDominatingNumber (mRelExists ε) = Cardinal.dominatingNumber) ↔
      Cardinal.boundingNumber = Cardinal.dominatingNumber := by
  obtain ⟨hb, hd⟩ := corollary_a116 hε
  rw [hb, hd]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.symm, h⟩⟩

/-- Whenever $\mathfrak{b} < \mathfrak{d}$, the literal printed statement of Corollary `\ref{a116}`
is false. -/
theorem corollary_a116_literal_false_of_lt {ε : ℝ} (hε : 0 < ε)
    (hbd : Cardinal.boundingNumber < Cardinal.dominatingNumber) :
    ¬ (SetTheory.relBoundingNumber (mRelExists ε) = Cardinal.boundingNumber ∧
        SetTheory.relDominatingNumber (mRelExists ε) = Cardinal.dominatingNumber) := by
  rw [corollary_a116_literal_iff hε]
  exact ne_of_lt hbd

/-- Theorem D (`\ref{mthmsix}`): for every $\varepsilon > 0$ and $k \ge 1$,
$\mathbf{M}_\forall^\varepsilon \cong_T \mathbf{R}_\forall^k$ and
$\mathbf{M}_\exists^\varepsilon \cong_T \mathbf{R}_\exists^k$, with
$\mathfrak{b}(\mathbf{M}_\forall^\varepsilon) = \mathfrak{b}$,
$\mathfrak{d}(\mathbf{M}_\forall^\varepsilon) = \mathfrak{d}$,
$\mathfrak{b}(\mathbf{M}_\exists^\varepsilon) = \mathfrak{d}$, and
$\mathfrak{d}(\mathbf{M}_\exists^\varepsilon) = \mathfrak{b}$. -/
theorem mainTheorem_six {ε : ℝ} {k : ℕ} (hε : 0 < ε) (hk : 1 ≤ k) :
    SetTheory.RelTukeyEquiv (mRelForall ε) (rRelForall k) ∧
      SetTheory.RelTukeyEquiv (mRelExists ε) (rRelExists k) ∧
      SetTheory.relBoundingNumber (mRelForall ε) = Cardinal.boundingNumber ∧
      SetTheory.relDominatingNumber (mRelForall ε) = Cardinal.dominatingNumber ∧
      SetTheory.relBoundingNumber (mRelExists ε) = Cardinal.dominatingNumber ∧
      SetTheory.relDominatingNumber (mRelExists ε) = Cardinal.boundingNumber := by
  obtain ⟨hbF, hdF⟩ := corollary_a83 hε
  obtain ⟨hbE, hdE⟩ := corollary_a116 hε
  exact ⟨mRelForall_tukeyEquiv_rRelForall hε hk, mRelExists_tukeyEquiv_rRelExists hε hk,
    hbF, hdF, hbE, hdE⟩

/-! ### Section 3 hierarchy and ZFC disproof of the reversed inequality -/

/-- No pair `(f, Y)` satisfies the summable capture relation `mSumRel`, because covering `Y` by
`[0, f(0))` and the intervals `[f(n), f(n+1)) ∩ Y` forces the sum of measures to be infinite. -/
theorem not_mSumRel (f : StrictMonoNat) (Y : InfiniteLebesguePos) : ¬ mSumRel f Y := by
  intro hsum
  have hsub : Y.1 ⊆ Set.Ico (0 : ℝ) (f.1 0 : ℝ) ∪
      ⋃ n : ℕ, (Set.Ico (f.1 n : ℝ) (f.1 (n + 1) : ℝ) ∩ Y.1) := by
    intro x hx
    by_cases hx0 : x < (f.1 0 : ℝ)
    · exact Or.inl ⟨Y.2.1 hx, hx0⟩
    · refine Or.inr ?_
      have hge0 : (f.1 0 : ℝ) ≤ x := not_lt.mp hx0
      have hex : ∃ m : ℕ, x < (f.1 (m + 1) : ℝ) := by
        obtain ⟨N, hN⟩ := exists_nat_gt x
        refine ⟨N, lt_of_lt_of_le hN ?_⟩
        exact Nat.cast_le.mpr (le_trans (Nat.le_succ N) (f.2.id_le (N + 1)))
      classical
      let n : ℕ := Nat.find hex
      have hn : x < (f.1 (n + 1) : ℝ) := Nat.find_spec hex
      have hge : (f.1 n : ℝ) ≤ x := by
        rcases hn_eq : n with _ | m
        · exact hge0
        · have hnot : ¬ x < (f.1 (m + 1) : ℝ) := Nat.find_min hex (by omega : m < n)
          exact not_lt.mp hnot
      exact Set.mem_iUnion.mpr ⟨n, ⟨hge, hn⟩, hx⟩
  have hle : volume Y.1 ≤ volume (Set.Ico (0 : ℝ) (f.1 0 : ℝ)) +
      ∑' n : ℕ, volume (Set.Ico (f.1 n : ℝ) (f.1 (n + 1) : ℝ) ∩ Y.1) := by
    calc
      volume Y.1
          ≤ volume (Set.Ico (0 : ℝ) (f.1 0 : ℝ) ∪
              ⋃ n : ℕ, (Set.Ico (f.1 n : ℝ) (f.1 (n + 1) : ℝ) ∩ Y.1)) := measure_mono hsub
      _ ≤ volume (Set.Ico (0 : ℝ) (f.1 0 : ℝ)) +
            volume (⋃ n : ℕ, (Set.Ico (f.1 n : ℝ) (f.1 (n + 1) : ℝ) ∩ Y.1)) :=
          measure_union_le _ _
      _ ≤ volume (Set.Ico (0 : ℝ) (f.1 0 : ℝ)) +
            ∑' n : ℕ, volume (Set.Ico (f.1 n : ℝ) (f.1 (n + 1) : ℝ) ∩ Y.1) :=
          add_le_add le_rfl (measure_iUnion_le _)
  have hhead : volume (Set.Ico (0 : ℝ) (f.1 0 : ℝ)) < ⊤ := by
    rw [Real.volume_Ico]
    exact ENNReal.ofReal_lt_top
  rw [Y.2.2] at hle
  exact not_lt_of_ge hle (ENNReal.add_lt_top.mpr ⟨hhead, hsum⟩)

/-- The summable capture relation implies every vanishing-sequence relation. -/
theorem mSumRel_imp_mVanishingRel (εSeq : ℕ → ℝ) (f : StrictMonoNat) (Y : InfiniteLebesguePos) :
    mSumRel f Y → mVanishingRel εSeq f Y :=
  fun h ↦ False.elim (not_mSumRel f Y h)

/-- If `εSeq` tends to `0` and `0 < ε`, then `mVanishingRel εSeq` implies `mRelForall ε`. -/
theorem mVanishingRel_imp_mRelForall {εSeq : ℕ → ℝ} {ε : ℝ}
    (hlim : Filter.Tendsto εSeq Filter.atTop (nhds 0)) (hε : 0 < ε)
    (f : StrictMonoNat) (Y : InfiniteLebesguePos) :
    mVanishingRel εSeq f Y → mRelForall ε f Y := by
  intro hvan
  have hlt : ∀ᶠ n in Filter.atTop, εSeq n < ε := hlim.eventually (Iio_mem_nhds hε)
  exact (hvan.and hlt).mono fun n ⟨hn1, hn2⟩ ↦
    hn1.trans (ENNReal.ofReal_le_ofReal hn2.le)

/-- For any sequence `εSeq` tending to `0` and any `ε > 0`,
$\mathbf{M}_\forall^\varepsilon \preceq_T \mathbf{M}_\forall^{\vec{\varepsilon}}$. -/
theorem mRelForall_tukeyLe_mVanishingRel {εSeq : ℕ → ℝ} {ε : ℝ}
    (hlim : Filter.Tendsto εSeq Filter.atTop (nhds 0)) (hε : 0 < ε) :
    SetTheory.RelTukeyLe (mRelForall ε) (mVanishingRel εSeq) :=
  ⟨id, id, fun f Y h ↦ mVanishingRel_imp_mRelForall hlim hε f Y h⟩

/-- For every real $\varepsilon$,
$\mathbf{M}_\forall^\varepsilon \preceq_T \mathbf{M}^{\mathrm{sum}}$. -/
theorem mRelForall_tukeyLe_mSumRel (ε : ℝ) :
    SetTheory.RelTukeyLe (mRelForall ε) mSumRel :=
  ⟨id, id, fun f Y h ↦ False.elim (not_mSumRel f Y h)⟩

/-- Because `mSumRel` is empty, its bounding number equals `1`. -/
theorem mSumRel_boundingNumber_eq_one :
    SetTheory.relBoundingNumber mSumRel = 1 := by
  apply le_antisymm
  · obtain ⟨f₀⟩ := instNonemptyStrictMonoNat
    have hunb : SetTheory.IsRelUnbounded mSumRel {f₀} := by
      rintro ⟨Y, hY⟩
      exact not_mSumRel f₀ Y (hY f₀ (Set.mem_singleton f₀))
    simpa only [Cardinal.mk_singleton] using SetTheory.relBoundingNumber_le_of_isRelUnbounded hunb
  · rw [SetTheory.le_relBoundingNumber_iff]
    · intro F hF
      obtain ⟨f, hf⟩ := hF.nonempty
      have h1 : #({f} : Set StrictMonoNat) ≤ #F :=
        Cardinal.mk_le_mk_of_subset (Set.singleton_subset_iff.mpr hf)
      simpa only [Cardinal.mk_singleton] using h1
    · obtain ⟨f₀⟩ := instNonemptyStrictMonoNat
      exact ⟨{f₀}, by rintro ⟨Y, hY⟩; exact not_mSumRel f₀ Y (hY f₀ rfl)⟩

/-- Because `mSumRel` is empty, it admits no dominating family. -/
theorem not_exists_isRelDominating_mSumRel :
    ¬ ∃ D : Set InfiniteLebesguePos, SetTheory.IsRelDominating mSumRel D := by
  rintro ⟨D, hD⟩
  obtain ⟨f₀⟩ := instNonemptyStrictMonoNat
  obtain ⟨Y, _, hrel⟩ := hD f₀
  exact not_mSumRel f₀ Y hrel

/-- The true Tukey direction gives
$\mathfrak{b}(\mathbf{M}^{\mathrm{sum}}) \le \mathfrak{b}(\mathbf{M}_\forall^\varepsilon)$
for every $\varepsilon > 0$. -/
theorem mSumRel_boundingNumber_le_mRelForall {ε : ℝ} (hε : 0 < ε) :
    SetTheory.relBoundingNumber mSumRel ≤ SetTheory.relBoundingNumber (mRelForall ε) :=
  (mRelForall_tukeyLe_mSumRel ε).relBoundingNumber_le (exists_isRelUnbounded_mRelForall hε)

/-- ZFC disproof of the reversed inequality in Section 3: for every $\varepsilon > 0$,
$\neg (\mathfrak{b}(\mathbf{M}_\forall^\varepsilon) \le \mathfrak{b}(\mathbf{M}^{\mathrm{sum}}))$,
since $\mathfrak{b}(\mathbf{M}_\forall^\varepsilon) = \mathfrak{b} \ge \aleph_1 > 1 =
\mathfrak{b}(\mathbf{M}^{\mathrm{sum}})$. -/
theorem not_mRelForall_boundingNumber_le_mSumRel {ε : ℝ} (hε : 0 < ε) :
    ¬ (SetTheory.relBoundingNumber (mRelForall ε) ≤ SetTheory.relBoundingNumber mSumRel) := by
  rw [(corollary_a83 hε).1, mSumRel_boundingNumber_eq_one]
  have h1lt : (1 : Cardinal) < Cardinal.boundingNumber :=
    lt_of_lt_of_le (lt_trans Cardinal.one_lt_aleph0 Cardinal.aleph0_lt_aleph_one)
      Cardinal.aleph_one_le_boundingNumber
  exact not_le_of_gt h1lt

end Papers.arxiv_2605_21215
