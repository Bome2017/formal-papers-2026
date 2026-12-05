module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matias Alvarado, Nicolás Arévalo-Hurtado,
   "The Lyapunov spectrum for Schneider map on $p\mathbb{Z}_p$", arXiv:2601.05915,
   https://arxiv.org/abs/2601.05915, DOI: https://doi.org/10.3934/dcds.2026169. Original paper
   copyright (c) 2027 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Geometric.PointwiseFrostman
public import Papers.arxiv_2601_05915.BoundedPressure

/-!
# Ultrametric Moran Covers, Gibbs Pointwise Dimensions, and Bowen's Formula

Ultrametric stopping-scale covers, exact ball-cylinder sandwiches, pointwise dimension asymptotics
for symbolic Gibbs pushforwards, and Bowen's Hausdorff dimension formula for the bounded-valuation
Schneider subsystems $(T_{p,n}, p\mathbb{Z}_{p,n} \setminus F)$ under standard Lean axioms:
1. **Prefix-word and cylinder preimage bridges**: `boundedPrefixWord`, valuation-sum Birkhoff
   identity `wordSumA_boundedPrefixWord_mul_log`, and pushforward cylinder measure equality
   `ambient_measure_wordCylinder_boundedPrefixWord`.
2. **Stopping scale and Moran cover (Lemma 6.1)**: `moranStopTime`, `moranPiece`, `moranCover`,
   exact ultrametric ball-cylinder inclusions, and `isMoranCover_moranCover` with uniform
   multiplicity bound $n(p - 1)$.
3. **Master Gibbs pointwise-dimension theorem**: `hasPointwiseDim_gibbs_iff` characterizing
   `HasPointwiseDim` at $\pi_n(\omega)$ by convergence of $(m P_n(\zeta) - S_m \zeta(\omega)) /
   S_m \log(\psi \circ \pi_n)(\omega)$, together with infinite lower pointwise dimension outside
   $p\mathbb{Z}_{p,n} \setminus F$ and Hausdorff dimension bridges from pointwise dimensions.
4. **Bowen's Hausdorff dimension formula (Lemma 3.1)**: `existsUnique_bowen_sum_eq`,
   `boundedGeomPressure_eq`, `bowen_formula_boundedValSet`, and $p = 2, n = 1$ boundary witnesses.

## Main declarations
- `Papers.arxiv_2601_05915.boundedPrefixWord`,
  `Papers.arxiv_2601_05915.wordSumA_boundedPrefixWord_mul_log`,
  `Papers.arxiv_2601_05915.preimage_boundedSymHomeomorph_wordCylinder`,
  `Papers.arxiv_2601_05915.ambient_measure_wordCylinder_boundedPrefixWord`.
- `Papers.arxiv_2601_05915.moranStopTime`, `Papers.arxiv_2601_05915.moranStopTime_spec`,
  `Papers.arxiv_2601_05915.existsUnique_moranStopTime`,
  `Papers.arxiv_2601_05915.moranPiece`, `Papers.arxiv_2601_05915.moranCover`,
  `Papers.arxiv_2601_05915.isMoranCover_moranCover`.
- `Papers.arxiv_2601_05915.hasPointwiseDim_gibbs_iff`,
  `Papers.arxiv_2601_05915.lowerPointwiseDim_map_subtype_eq_top_of_notMem`,
  `Papers.arxiv_2601_05915.ofReal_le_dimH_of_lowerPointwiseDim`,
  `Papers.arxiv_2601_05915.dimH_le_of_upperPointwiseDim_le`.
- `Papers.arxiv_2601_05915.existsUnique_bowen_sum_eq`,
  `Papers.arxiv_2601_05915.boundedGeomPressure_eq`,
  `Papers.arxiv_2601_05915.bowen_formula_boundedValSet`,
  `Papers.arxiv_2601_05915.dimH_boundedValSet_two_one_eq_zero`,
  `Papers.arxiv_2601_05915.not_exists_pos_bowen_root_two_one`.

## Source correspondence
Section 3 (`\label{BowenFormula}`, lines 653--659) and Sections 6.1--6.2 (`\label{MoranCover}`,
lines 967--1065) of Matias Alvarado and Nicolás Arévalo-Hurtado, *The Lyapunov spectrum for
Schneider map on $p\mathbb{Z}_p$* (`arXiv:2601.05915`).

## Formalization Notes
In Lemma 3.1 (`\label{BowenFormula}`, `arXiv:2601.05915`, lines 653--659 and 983--990), the root
$\tilde{s}$ of $\sum_{k=1}^n p^{-k\tilde{s}} = 1/(p - 1)$ is described as strictly positive for all
$n \ge 1$. When $p = 2$ and $n = 1$, $p\mathbb{Z}_{2,1} \setminus F = \{-2\}$ is a singleton of
Hausdorff dimension $0$ and $2^{-\tilde{s}} = 1$ has unique real solution $\tilde{s} = 0$
(`dimH_boundedValSet_two_one_eq_zero`, `not_exists_pos_bowen_root_two_one`); $\tilde{s} \ge 0$
holds for all $n \ge 1$, with $\tilde{s} > 0 \iff 2 \le n(p - 1)$ (`bowen_formula_boundedValSet`).
-/

public section

open Dynamics Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2601_05915

/-! ### 1. Prefix Words and Symbolic-to-$p$-adic Cylinder Bridges -/

section PrefixWordCombinatorics
variable (p n : ℕ)

/-- Length-$m$ prefix word in `SchneiderSymbol p` read off from a symbolic path
`ω : OneSidedMarkovSpace (FullRel (BoundedSymbol p n))`. -/
def boundedPrefixWord (ω : OneSidedMarkovSpace (FullRel (BoundedSymbol p n))) (m : ℕ) :
    List (SchneiderSymbol p) :=
  List.ofFn fun i : Fin m ↦ toSchneiderSymbol (ω.1 i.1)

lemma boundedPrefixWord_def (ω : OneSidedMarkovSpace (FullRel (BoundedSymbol p n))) (m : ℕ) :
    boundedPrefixWord p n ω m = List.ofFn fun i : Fin m ↦ toSchneiderSymbol (ω.1 i.1) := by
  unfold boundedPrefixWord; rfl

@[simp]
theorem length_boundedPrefixWord (ω : OneSidedMarkovSpace (FullRel (BoundedSymbol p n))) (m : ℕ) :
    (boundedPrefixWord p n ω m).length = m := by
  rw [boundedPrefixWord_def, List.length_ofFn]

@[simp]
theorem boundedPrefixWord_zero (ω : OneSidedMarkovSpace (FullRel (BoundedSymbol p n))) :
    boundedPrefixWord p n ω 0 = [] := by
  rw [boundedPrefixWord_def]; simp

theorem boundedPrefixWord_succ (ω : OneSidedMarkovSpace (FullRel (BoundedSymbol p n))) (m : ℕ) :
    boundedPrefixWord p n ω (m + 1) =
      boundedPrefixWord p n ω m ++ [toSchneiderSymbol (ω.1 m)] := by
  rw [boundedPrefixWord_def, boundedPrefixWord_def]
  exact List.ext_getElem (by simp) fun j hj1 _ ↦ by
    rw [List.getElem_ofFn]
    by_cases hjm : j < m
    · rw [List.getElem_append_left (by simpa using hjm), List.getElem_ofFn]
    · have hjeq : j = m := by simp at hj1; omega
      subst hjeq
      rw [List.getElem_append_right (by simp)]; simp

theorem take_boundedPrefixWord {ω : OneSidedMarkovSpace (FullRel (BoundedSymbol p n))}
    {k m : ℕ} (hkm : k ≤ m) :
    (boundedPrefixWord p n ω m).take k = boundedPrefixWord p n ω k := by
  rw [boundedPrefixWord_def, boundedPrefixWord_def]
  exact List.ext_getElem (by simp [hkm]) fun _ _ _ ↦ by simp

theorem wordSumA_boundedPrefixWord (ω : OneSidedMarkovSpace (FullRel (BoundedSymbol p n)))
    (m : ℕ) :
    wordSumA (boundedPrefixWord p n ω m) = ∑ k ∈ Finset.range m, (ω.1 k).1.1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [boundedPrefixWord_succ, wordSumA_append, ih, Finset.sum_range_succ, wordSumA_cons,
      wordSumA_nil, add_zero, toSchneiderSymbol_fst]

theorem le_wordSumA_boundedPrefixWord (ω : OneSidedMarkovSpace (FullRel (BoundedSymbol p n)))
    (m : ℕ) :
    m ≤ wordSumA (boundedPrefixWord p n ω m) := by
  simpa using length_le_wordSumA (boundedPrefixWord p n ω m)

theorem wordSumA_boundedPrefixWord_lt_succ
    (ω : OneSidedMarkovSpace (FullRel (BoundedSymbol p n))) (m : ℕ) :
    wordSumA (boundedPrefixWord p n ω m) < wordSumA (boundedPrefixWord p n ω (m + 1)) := by
  rw [boundedPrefixWord_succ, wordSumA_append, wordSumA_cons, wordSumA_nil, add_zero,
    toSchneiderSymbol_fst]
  have := (ω.1 m).1.2.1; omega

theorem wordSumA_boundedPrefixWord_mono {ω : OneSidedMarkovSpace (FullRel (BoundedSymbol p n))}
    {k m : ℕ} (hkm : k ≤ m) :
    wordSumA (boundedPrefixWord p n ω k) ≤ wordSumA (boundedPrefixWord p n ω m) := by
  rw [wordSumA_boundedPrefixWord, wordSumA_boundedPrefixWord]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hkm)

theorem wordSumA_boundedPrefixWord_succ_le
    (ω : OneSidedMarkovSpace (FullRel (BoundedSymbol p n))) (m : ℕ) :
    wordSumA (boundedPrefixWord p n ω (m + 1)) ≤ wordSumA (boundedPrefixWord p n ω m) + n := by
  rw [boundedPrefixWord_succ, wordSumA_append, wordSumA_cons, wordSumA_nil, add_zero,
    toSchneiderSymbol_fst]
  exact Nat.add_le_add_left (ω.1 m).1.2.2 _

theorem wordSumA_boundedPrefixWord_le_mul
    (ω : OneSidedMarkovSpace (FullRel (BoundedSymbol p n))) (m : ℕ) :
    wordSumA (boundedPrefixWord p n ω m) ≤ m * n := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc wordSumA (boundedPrefixWord p n ω (m + 1))
        ≤ wordSumA (boundedPrefixWord p n ω m) + n := wordSumA_boundedPrefixWord_succ_le p n ω m
      _ ≤ m * n + n := Nat.add_le_add_right ih n
      _ = (m + 1) * n := by ring

end PrefixWordCombinatorics

section PrefixWordBridge
variable (p n : ℕ) [hp : Fact p.Prime]

/-- Valuation sum times $\log p$ equals the Birkhoff sum of `boundedLogPsi p n`. -/
theorem wordSumA_boundedPrefixWord_mul_log
    (ω : OneSidedMarkovSpace (FullRel (BoundedSymbol p n))) (m : ℕ) :
    (wordSumA (boundedPrefixWord p n ω m) : ℝ) * Real.log p =
      birkhoffSum (oneSidedMarkovShift (FullRel (BoundedSymbol p n))) (boundedLogPsi p n) m ω := by
  rw [wordSumA_boundedPrefixWord, Nat.cast_sum, Finset.sum_mul, birkhoffSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [boundedLogPsi_apply, oneSidedMarkovShift_iterate_val_apply, zero_add]

/-- Every coded point `(boundedSymHomeomorph p n ω).1` belongs to its $m$-th prefix cylinder. -/
theorem boundedSymHomeomorph_mem_wordCylinder
    (ω : OneSidedMarkovSpace (FullRel (BoundedSymbol p n))) (m : ℕ) :
    (boundedSymHomeomorph p n ω).1 ∈ wordCylinder (boundedPrefixWord p n ω m) := by
  rw [boundedSymHomeomorph_apply, coe_boundedCodingHomeomorph_apply, boundedPrefixWord_def]
  exact codingMap_mem_wordCylinder_ofFn (fun k ↦ toSchneiderSymbol (ω.1 k)) m

/-- Preimage of an ambient `wordCylinder` under `Subtype.val ∘ boundedSymHomeomorph p n` is the
corresponding symbolic `oneSidedCylinder`. -/
theorem preimage_boundedSymHomeomorph_wordCylinder_ofFn {m : ℕ} (w : Fin m → BoundedSymbol p n) :
    ((Subtype.val : ↥(boundedValSet p n \ finiteExpansionSet p) →
        ↥(IsLocalRing.maximalIdeal ℤ_[p])) ∘ boundedSymHomeomorph p n) ⁻¹'
      wordCylinder (List.ofFn fun i : Fin m ↦ toSchneiderSymbol (w i)) =
    oneSidedCylinder (FullRel (BoundedSymbol p n)) w := by
  ext ω
  simp only [Set.mem_preimage, Function.comp_apply, mem_oneSidedCylinder_iff]
  constructor
  · intro hmem
    have hself := boundedSymHomeomorph_mem_wordCylinder p n ω m
    rw [boundedPrefixWord_def] at hself
    have heq : (List.ofFn fun i : Fin m ↦ toSchneiderSymbol (ω.1 i.1)) =
        List.ofFn fun i : Fin m ↦ toSchneiderSymbol (w i) := by
      by_contra hne
      exact Set.disjoint_left.mp (disjoint_wordCylinder_of_length_eq (by simp) hne) hself hmem
    intro j
    have hj := congrArg (fun l : List (SchneiderSymbol p) ↦ l[j.1]?) heq
    simp only [List.getElem?_ofFn, j.2, ↓reduceDIte, Option.some.injEq] at hj
    exact toSchneiderSymbol_injective hj
  · intro hω
    have heq : (List.ofFn fun i : Fin m ↦ toSchneiderSymbol (w i)) = boundedPrefixWord p n ω m := by
      rw [boundedPrefixWord_def]
      exact congrArg List.ofFn (funext fun i ↦ congrArg toSchneiderSymbol (hω i).symm)
    rw [heq]
    exact boundedSymHomeomorph_mem_wordCylinder p n ω m

/-- Prefix cylinder preimage identity for `boundedPrefixWord p n ω m`. -/
theorem preimage_boundedSymHomeomorph_wordCylinder
    (ω : OneSidedMarkovSpace (FullRel (BoundedSymbol p n))) (m : ℕ) :
    ((Subtype.val : ↥(boundedValSet p n \ finiteExpansionSet p) →
        ↥(IsLocalRing.maximalIdeal ℤ_[p])) ∘ boundedSymHomeomorph p n) ⁻¹'
      wordCylinder (boundedPrefixWord p n ω m) =
    oneSidedCylinder (FullRel (BoundedSymbol p n)) (fun i : Fin m ↦ ω.1 i.1) := by
  rw [boundedPrefixWord_def]
  exact preimage_boundedSymHomeomorph_wordCylinder_ofFn p n (fun i : Fin m ↦ ω.1 i.1)

/-- Ambient pushforward measure of `wordCylinder (boundedPrefixWord p n ω m)` equals the symbolic
cylinder measure `μ (oneSidedCylinder ...)`. -/
theorem ambient_measure_wordCylinder_boundedPrefixWord
    (μ : Measure (OneSidedMarkovSpace (FullRel (BoundedSymbol p n))))
    (ω : OneSidedMarkovSpace (FullRel (BoundedSymbol p n))) (m : ℕ) :
    ((μ.map (boundedSymMeasurableEquiv p n)).map Subtype.val)
        (wordCylinder (boundedPrefixWord p n ω m)) =
      μ (oneSidedCylinder (FullRel (BoundedSymbol p n)) (fun i : Fin m ↦ ω.1 i.1)) := by
  rw [Measure.map_apply measurable_subtype_coe (measurableSet_wordCylinder _),
    Measure.map_apply (boundedSymMeasurableEquiv p n).measurable
      ((measurableSet_wordCylinder _).preimage measurable_subtype_coe),
    ← Set.preimage_comp]
  have hcomp : (Subtype.val : ↥(boundedValSet p n \ finiteExpansionSet p) →
      ↥(IsLocalRing.maximalIdeal ℤ_[p])) ∘ boundedSymMeasurableEquiv p n =
      Subtype.val ∘ boundedSymHomeomorph p n := by
    ext ω'; simp
  rw [hcomp, preimage_boundedSymHomeomorph_wordCylinder]

theorem ambient_measureReal_wordCylinder_boundedPrefixWord
    (μ : Measure (OneSidedMarkovSpace (FullRel (BoundedSymbol p n))))
    (ω : OneSidedMarkovSpace (FullRel (BoundedSymbol p n))) (m : ℕ) :
    (((μ.map (boundedSymMeasurableEquiv p n)).map Subtype.val)).real
        (wordCylinder (boundedPrefixWord p n ω m)) =
      μ.real (oneSidedCylinder (FullRel (BoundedSymbol p n)) (fun i : Fin m ↦ ω.1 i.1)) := by
  simp [Measure.real, ambient_measure_wordCylinder_boundedPrefixWord]

end PrefixWordBridge

/-! ### 2. Stopping Scale `moranStopTime` and Moran Cover (Lemma 6.1) -/

section MoranCover
variable (p n : ℕ) [hp : Fact p.Prime]

lemma exists_zpow_wordSumA_lt {r : ℝ} (hr0 : 0 < r)
    (ω : OneSidedMarkovSpace (FullRel (BoundedSymbol p n))) :
    ∃ m : ℕ, (p : ℝ) ^ (-(wordSumA (boundedPrefixWord p n ω m) : ℤ)) < r := by
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
  obtain ⟨M, hM⟩ := PadicInt.exists_pow_neg_lt p hr0
  refine ⟨M + 1, (zpow_le_zpow_right₀ hp1.le ?_).trans_lt hM⟩
  have := le_wordSumA_boundedPrefixWord p n ω (M + 1); omega

/-- Stopping scale $m_r(\omega) \in \mathbb{N}$ at radius $r$: for $0 < r \le 1$, the unique
$m \ge 1$ with $p^{-S_m(\omega)} < r \le p^{-S_{m-1}(\omega)}$; otherwise $0$. -/
noncomputable def moranStopTime (r : ℝ)
    (ω : OneSidedMarkovSpace (FullRel (BoundedSymbol p n))) : ℕ := by
  classical
  exact if hr : 0 < r ∧ r ≤ 1 then Nat.find (exists_zpow_wordSumA_lt p n hr.1 ω) else 0

lemma moranStopTime_def (r : ℝ) (ω : OneSidedMarkovSpace (FullRel (BoundedSymbol p n))) :
    moranStopTime p n r ω = (by
      classical
      exact if hr : 0 < r ∧ r ≤ 1 then Nat.find (exists_zpow_wordSumA_lt p n hr.1 ω) else 0) := by
  unfold moranStopTime; rfl

theorem moranStopTime_of_not_Ioc {r : ℝ} (hr : ¬ (0 < r ∧ r ≤ 1))
    (ω : OneSidedMarkovSpace (FullRel (BoundedSymbol p n))) :
    moranStopTime p n r ω = 0 := by
  classical
  rw [moranStopTime_def, dite_eq_right hr]

/-- Specification of `moranStopTime` on $0 < r \le 1$: $1 \le m_r(\omega)$ and
$p^{-S_m(\omega)} < r \le p^{-S_{m-1}(\omega)}$. -/
theorem moranStopTime_spec {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (ω : OneSidedMarkovSpace (FullRel (BoundedSymbol p n))) :
    1 ≤ moranStopTime p n r ω ∧
      (p : ℝ) ^ (-(wordSumA (boundedPrefixWord p n ω (moranStopTime p n r ω)) : ℤ)) < r ∧
      r ≤ (p : ℝ) ^ (-(wordSumA (boundedPrefixWord p n ω (moranStopTime p n r ω - 1)) : ℤ)) := by
  classical
  have hr : 0 < r ∧ r ≤ 1 := ⟨hr0, hr1⟩
  have heq : moranStopTime p n r ω = Nat.find (exists_zpow_wordSumA_lt p n hr0 ω) := by
    rw [moranStopTime_def, dite_eq_left hr]
  have hspec := Nat.find_spec (exists_zpow_wordSumA_lt p n hr0 ω)
  have hne0 : Nat.find (exists_zpow_wordSumA_lt p n hr0 ω) ≠ 0 := fun h0 ↦ by
    rw [h0] at hspec; simp at hspec; linarith
  have h1 : 1 ≤ moranStopTime p n r ω := heq ▸ Nat.one_le_iff_ne_zero.mpr hne0
  have hprev := Nat.find_min (exists_zpow_wordSumA_lt p n hr0 ω) (Nat.sub_one_lt hne0)
  rw [← heq] at hspec hprev
  exact ⟨h1, hspec, not_lt.mp hprev⟩

/-- Uniqueness of the stopping scale $m \ge 1$ satisfying
$p^{-S_m(\omega)} < r \le p^{-S_{m-1}(\omega)}$. -/
theorem existsUnique_moranStopTime {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (ω : OneSidedMarkovSpace (FullRel (BoundedSymbol p n))) :
    ∃! m : ℕ, 1 ≤ m ∧
      (p : ℝ) ^ (-(wordSumA (boundedPrefixWord p n ω m) : ℤ)) < r ∧
      r ≤ (p : ℝ) ^ (-(wordSumA (boundedPrefixWord p n ω (m - 1)) : ℤ)) := by
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
  refine ⟨moranStopTime p n r ω, moranStopTime_spec p n hr0 hr1 ω, fun m ⟨hm1, hlt, hge⟩ ↦ ?_⟩
  obtain ⟨hm0_1, hlt0, hge0⟩ := moranStopTime_spec p n hr0 hr1 ω
  set m₀ := moranStopTime p n r ω
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have hle := wordSumA_boundedPrefixWord_mono p n (ω := ω) (k := m) (m := m₀ - 1) (by omega)
    linarith [zpow_le_zpow_right₀ hp1.le (show -(wordSumA (boundedPrefixWord p n ω (m₀ - 1)) : ℤ) ≤
      -(wordSumA (boundedPrefixWord p n ω m) : ℤ) by omega)]
  · have hle := wordSumA_boundedPrefixWord_mono p n (ω := ω) (k := m₀) (m := m - 1) (by omega)
    linarith [zpow_le_zpow_right₀ hp1.le (show -(wordSumA (boundedPrefixWord p n ω (m - 1)) : ℤ) ≤
      -(wordSumA (boundedPrefixWord p n ω m₀) : ℤ) by omega)]

/-- Uniform upper bound on `moranStopTime p n r ω` across all `ω`. -/
theorem exists_moranStopTime_le (r : ℝ) :
    ∃ N : ℕ, ∀ ω : OneSidedMarkovSpace (FullRel (BoundedSymbol p n)),
      moranStopTime p n r ω ≤ N := by
  classical
  by_cases hr : 0 < r ∧ r ≤ 1
  · have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
    obtain ⟨M, hM⟩ := PadicInt.exists_pow_neg_lt p hr.1
    refine ⟨M + 1, fun ω ↦ ?_⟩
    rw [moranStopTime_def, dite_eq_left hr]
    refine Nat.find_min' _ ((zpow_le_zpow_right₀ hp1.le ?_).trans_lt hM)
    have := le_wordSumA_boundedPrefixWord p n ω (M + 1); omega
  · exact ⟨0, fun ω ↦ by rw [moranStopTime_of_not_Ioc p n hr]⟩

/-- For any $\omega$, `moranStopTime p n r ω → ∞` as $r \to 0^+$. -/
theorem tendsto_moranStopTime_atTop (ω : OneSidedMarkovSpace (FullRel (BoundedSymbol p n))) :
    Tendsto (fun r : ℝ ↦ moranStopTime p n r ω) (𝓝[>] 0) atTop := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
  rw [Filter.tendsto_atTop]
  intro M
  let r₀ : ℝ := min 1 ((p : ℝ) ^ (-(wordSumA (boundedPrefixWord p n ω M) : ℤ)))
  have hr₀_pos : 0 < r₀ := lt_min zero_lt_one (zpow_pos hp0 _)
  filter_upwards [Ioo_mem_nhdsGT hr₀_pos] with r ⟨hr_pos, hr_lt⟩
  have hr1 : r ≤ 1 := (hr_lt.trans_le (min_le_left _ _)).le
  have hr_zpow : r < (p : ℝ) ^ (-(wordSumA (boundedPrefixWord p n ω M) : ℤ)) :=
    hr_lt.trans_le (min_le_right _ _)
  obtain ⟨_, hlt_r, _⟩ := moranStopTime_spec p n hr_pos hr1 ω
  by_contra hlt; push Not at hlt
  have hle : wordSumA (boundedPrefixWord p n ω (moranStopTime p n r ω)) ≤
      wordSumA (boundedPrefixWord p n ω M) :=
    wordSumA_boundedPrefixWord_mono p n hlt.le
  have hz := zpow_le_zpow_right₀ hp1.le
    (show -(wordSumA (boundedPrefixWord p n ω M) : ℤ) ≤
      -(wordSumA (boundedPrefixWord p n ω (moranStopTime p n r ω)) : ℤ) by omega)
  linarith

/-- Logarithmic sandwich `-log r < S_{m_r}(log ψ)(ω) ≤ -log r + n log p` for `0 < r ≤ 1`. -/
theorem birkhoffSum_boundedLogPsi_moranStopTime_bounds {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (ω : OneSidedMarkovSpace (FullRel (BoundedSymbol p n))) :
    -Real.log r <
        birkhoffSum (oneSidedMarkovShift (FullRel (BoundedSymbol p n))) (boundedLogPsi p n)
          (moranStopTime p n r ω) ω ∧
      birkhoffSum (oneSidedMarkovShift (FullRel (BoundedSymbol p n))) (boundedLogPsi p n)
          (moranStopTime p n r ω) ω ≤
        -Real.log r + (n : ℝ) * Real.log p := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hlogp : 0 ≤ Real.log p := Real.log_nonneg (Nat.one_le_cast.mpr hp.out.one_lt.le)
  obtain ⟨hm1, hlt, hge⟩ := moranStopTime_spec p n hr0 hr1 ω
  set m := moranStopTime p n r ω
  rw [← wordSumA_boundedPrefixWord_mul_log]
  have hlog_lt := Real.log_lt_log (zpow_pos hp0 _) hlt
  have hlog_ge := Real.log_le_log hr0 hge
  rw [Real.log_zpow, Int.cast_neg, Int.cast_natCast, neg_mul] at hlog_lt
  rw [Real.log_zpow, Int.cast_neg, Int.cast_natCast, neg_mul] at hlog_ge
  have hstep : (wordSumA (boundedPrefixWord p n ω m) : ℝ) ≤
      (wordSumA (boundedPrefixWord p n ω (m - 1)) : ℝ) + (n : ℝ) := by
    have hm_eq : m = (m - 1) + 1 := by omega
    have hstep' := wordSumA_boundedPrefixWord_succ_le p n ω (m - 1)
    rw [← hm_eq] at hstep'
    exact_mod_cast hstep'
  refine ⟨by linarith, ?_⟩
  have hmul := mul_le_mul_of_nonneg_right hstep hlogp
  linarith

/-- **Exact ultrametric ball-cylinder sandwich**: for $0 < r \le 1$, $x = \pi_n(\omega)$, and
$m = m_r(\omega)$, $I_{w_m(\omega)} \subseteq B(x, r) \subseteq I_{w_{m-1}(\omega)}$. -/
theorem wordCylinder_moranStopTime_subset_ball_and_subset {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (ω : OneSidedMarkovSpace (FullRel (BoundedSymbol p n))) :
    wordCylinder (boundedPrefixWord p n ω (moranStopTime p n r ω)) ⊆
        Metric.ball (boundedSymHomeomorph p n ω).1 r ∧
      Metric.ball (boundedSymHomeomorph p n ω).1 r ⊆
        wordCylinder (boundedPrefixWord p n ω (moranStopTime p n r ω - 1)) := by
  obtain ⟨_, hlt, hge⟩ := moranStopTime_spec p n hr0 hr1 ω
  rw [wordCylinder_eq_ball (boundedSymHomeomorph_mem_wordCylinder p n ω _),
    wordCylinder_eq_ball (boundedSymHomeomorph_mem_wordCylinder p n ω _)]
  exact ⟨Metric.ball_subset_ball hlt.le, Metric.ball_subset_ball hge⟩

/-- Pushforward ball-cylinder measure sandwich:
$\mu(C_{m_r(\omega)}) \le \nu(B(\pi_n(\omega), r)) \le \mu(C_{m_r(\omega)-1})$. -/
theorem measure_ball_moranStopTime_sandwich
    (μ : Measure (OneSidedMarkovSpace (FullRel (BoundedSymbol p n))))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (ω : OneSidedMarkovSpace (FullRel (BoundedSymbol p n))) :
    let ν := ((μ.map (boundedSymMeasurableEquiv p n)).map Subtype.val)
    let m := moranStopTime p n r ω
    μ (oneSidedCylinder (FullRel (BoundedSymbol p n)) (fun i : Fin m ↦ ω.1 i.1)) ≤
        ν (Metric.ball (boundedSymHomeomorph p n ω).1 r) ∧
      ν (Metric.ball (boundedSymHomeomorph p n ω).1 r) ≤
        μ (oneSidedCylinder (FullRel (BoundedSymbol p n)) (fun i : Fin (m - 1) ↦ ω.1 i.1)) := by
  dsimp only
  obtain ⟨hsub1, hsub2⟩ := wordCylinder_moranStopTime_subset_ball_and_subset p n hr0 hr1 ω
  rw [← ambient_measure_wordCylinder_boundedPrefixWord p n μ ω (moranStopTime p n r ω),
    ← ambient_measure_wordCylinder_boundedPrefixWord p n μ ω (moranStopTime p n r ω - 1)]
  exact ⟨measure_mono hsub1, measure_mono hsub2⟩

/-- Stopping cylinder piece $R_r(\omega) \subseteq p\mathbb{Z}_{p,n} \setminus F$ associated to
$\omega$ at scale $r$. -/
noncomputable def moranPiece (r : ℝ) (ω : OneSidedMarkovSpace (FullRel (BoundedSymbol p n))) :
    Set ↥(boundedValSet p n \ finiteExpansionSet p) :=
  Subtype.val ⁻¹' wordCylinder (boundedPrefixWord p n ω (moranStopTime p n r ω))

lemma moranPiece_def (r : ℝ) (ω : OneSidedMarkovSpace (FullRel (BoundedSymbol p n))) :
    moranPiece p n r ω =
      Subtype.val ⁻¹' wordCylinder (boundedPrefixWord p n ω (moranStopTime p n r ω)) := by
  unfold moranPiece; rfl

theorem self_mem_moranPiece (r : ℝ) (ω : OneSidedMarkovSpace (FullRel (BoundedSymbol p n))) :
    boundedSymHomeomorph p n ω ∈ moranPiece p n r ω := by
  rw [moranPiece_def, Set.mem_preimage]
  exact boundedSymHomeomorph_mem_wordCylinder p n ω _

theorem preimage_boundedSymHomeomorph_moranPiece (r : ℝ)
    (ω : OneSidedMarkovSpace (FullRel (BoundedSymbol p n))) :
    boundedSymHomeomorph p n ⁻¹' moranPiece p n r ω =
      oneSidedCylinder (FullRel (BoundedSymbol p n))
        (fun i : Fin (moranStopTime p n r ω) ↦ ω.1 i.1) := by
  rw [moranPiece_def, ← Set.preimage_comp, preimage_boundedSymHomeomorph_wordCylinder]

theorem moranStopTime_eq_of_mem_moranPiece {r : ℝ}
    {ω ω' : OneSidedMarkovSpace (FullRel (BoundedSymbol p n))}
    (hmem : boundedSymHomeomorph p n ω' ∈ moranPiece p n r ω) :
    moranStopTime p n r ω' = moranStopTime p n r ω ∧
      moranPiece p n r ω' = moranPiece p n r ω := by
  have hcyl : ω' ∈ oneSidedCylinder (FullRel (BoundedSymbol p n))
      (fun i : Fin (moranStopTime p n r ω) ↦ ω.1 i.1) := by
    rwa [← preimage_boundedSymHomeomorph_moranPiece]
  have hpref : ∀ k ≤ moranStopTime p n r ω,
      boundedPrefixWord p n ω' k = boundedPrefixWord p n ω k := fun k hk ↦ by
    rw [boundedPrefixWord_def, boundedPrefixWord_def]
    exact congrArg List.ofFn (funext fun i ↦ congrArg toSchneiderSymbol
      (mem_oneSidedCylinder_iff.mp hcyl ⟨i.1, i.2.trans_le hk⟩))
  by_cases hr : 0 < r ∧ r ≤ 1
  · obtain ⟨hm1, hlt, hge⟩ := moranStopTime_spec p n hr.1 hr.2 ω
    have hm_eq : moranStopTime p n r ω' = moranStopTime p n r ω :=
      ((existsUnique_moranStopTime p n hr.1 hr.2 ω').unique
        (moranStopTime_spec p n hr.1 hr.2 ω')
        ⟨hm1, by rwa [hpref _ le_rfl], by rwa [hpref _ (Nat.sub_le _ _)]⟩)
    exact ⟨hm_eq, by rw [moranPiece_def, moranPiece_def, hm_eq, hpref _ le_rfl]⟩
  · have h0' := moranStopTime_of_not_Ioc p n hr ω'
    have h0 := moranStopTime_of_not_Ioc p n hr ω
    exact ⟨h0'.trans h0.symm, by simp [moranPiece_def, h0', h0]⟩

lemma finite_range_moranPiece (r : ℝ) : Set.Finite (Set.range (moranPiece p n r)) := by
  obtain ⟨N, hN⟩ := exists_moranStopTime_le p n r
  let f : (Σ m : Fin (N + 1), (Fin m.1 → BoundedSymbol p n)) →
      Set ↥(boundedValSet p n \ finiteExpansionSet p) :=
    fun ⟨m, w⟩ ↦ Subtype.val ⁻¹' wordCylinder (List.ofFn fun i : Fin m.1 ↦ toSchneiderSymbol (w i))
  refine (Set.finite_range f).subset ?_
  rintro _ ⟨ω, rfl⟩
  exact ⟨⟨⟨moranStopTime p n r ω, Nat.lt_succ_of_le (hN ω)⟩, fun i ↦ ω.1 i.1⟩,
    by simp [f, moranPiece_def, boundedPrefixWord_def]⟩

/-- Finite Moran cover $\mathcal{R}_r$ of `↥(boundedValSet p n \ finiteExpansionSet p)` at scale
$r$. -/
noncomputable def moranCover (r : ℝ) : Finset (Set ↥(boundedValSet p n \ finiteExpansionSet p)) :=
  (finite_range_moranPiece p n r).toFinset

lemma moranCover_def (r : ℝ) :
    moranCover p n r = (finite_range_moranPiece p n r).toFinset := by
  unfold moranCover; rfl

@[simp]
theorem mem_moranCover_iff {r : ℝ} {R : Set ↥(boundedValSet p n \ finiteExpansionSet p)} :
    R ∈ moranCover p n r ↔ ∃ ω, moranPiece p n r ω = R := by
  rw [moranCover_def, Set.Finite.mem_toFinset, Set.mem_range]

/-- Pieces in `moranCover p n r` intersecting the radius-$r$ ball around $x$. -/
noncomputable def moranIntersectingPieces (r : ℝ)
    (x : ↥(boundedValSet p n \ finiteExpansionSet p)) :
    Finset (Set ↥(boundedValSet p n \ finiteExpansionSet p)) := by
  classical
  exact (moranCover p n r).filter fun R ↦ (R ∩ (Subtype.val ⁻¹' Metric.ball x.1 r)).Nonempty

lemma moranIntersectingPieces_def (r : ℝ) (x : ↥(boundedValSet p n \ finiteExpansionSet p)) :
    moranIntersectingPieces p n r x = (by
      classical
      exact (moranCover p n r).filter
        fun R ↦ (R ∩ (Subtype.val ⁻¹' Metric.ball x.1 r)).Nonempty) := by
  unfold moranIntersectingPieces; rfl

@[simp]
theorem mem_moranIntersectingPieces_iff {r : ℝ} {x : ↥(boundedValSet p n \ finiteExpansionSet p)}
    {R : Set ↥(boundedValSet p n \ finiteExpansionSet p)} :
    R ∈ moranIntersectingPieces p n r x ↔
      R ∈ moranCover p n r ∧ (R ∩ (Subtype.val ⁻¹' Metric.ball x.1 r)).Nonempty := by
  classical
  rw [moranIntersectingPieces_def, Finset.mem_filter]

/-- For every $1 \le n$ and $r > 0$, `moranCover p n r` is a finite clopen partition of
`↥(boundedValSet p n \ finiteExpansionSet p)` into nonempty pieces such that every radius-$r$ ball
meets at most $n(p - 1)$ pieces. -/
theorem isMoranCover_moranCover {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr0 : 0 < r) :
    (∀ R ∈ moranCover p n r, R.Nonempty ∧ IsClopen R) ∧
      (moranCover p n r : Set (Set ↥(boundedValSet p n \ finiteExpansionSet p))).PairwiseDisjoint
        id ∧
      (⋃ R ∈ moranCover p n r, R) = Set.univ ∧
      ∀ x : ↥(boundedValSet p n \ finiteExpansionSet p),
        (moranIntersectingPieces p n r x).card ≤ n * (p - 1) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R hR
    obtain ⟨ω, rfl⟩ := (mem_moranCover_iff p n).mp hR
    exact ⟨⟨boundedSymHomeomorph p n ω, self_mem_moranPiece p n r ω⟩,
      (isClopen_wordCylinder _).preimage continuous_subtype_val⟩
  · intro R₁ hR₁ R₂ hR₂ hne
    obtain ⟨ω₁, rfl⟩ := (mem_moranCover_iff p n).mp hR₁
    obtain ⟨ω₂, rfl⟩ := (mem_moranCover_iff p n).mp hR₂
    refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ hne ?_
    have hz : z = boundedSymHomeomorph p n ((boundedSymHomeomorph p n).symm z) :=
      ((boundedSymHomeomorph p n).apply_symm_apply z).symm
    rw [hz] at hz₁ hz₂
    exact (moranStopTime_eq_of_mem_moranPiece p n hz₁).2.symm.trans
      (moranStopTime_eq_of_mem_moranPiece p n hz₂).2
  · ext z
    simp only [Set.mem_iUnion, mem_moranCover_iff, Set.mem_univ, iff_true]
    refine ⟨moranPiece p n r ((boundedSymHomeomorph p n).symm z),
      ⟨(boundedSymHomeomorph p n).symm z, rfl⟩, ?_⟩
    simpa using self_mem_moranPiece p n r ((boundedSymHomeomorph p n).symm z)
  · intro x
    by_cases hr1 : r ≤ 1
    · let ω := (boundedSymHomeomorph p n).symm x
      have hx_eq : boundedSymHomeomorph p n ω = x := (boundedSymHomeomorph p n).apply_symm_apply x
      let m := moranStopTime p n r ω
      have hm_spec := moranStopTime_spec p n hr0 hr1 ω
      have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
      let f : BoundedSymbol p n → Set ↥(boundedValSet p n \ finiteExpansionSet p) := fun s ↦
        Subtype.val ⁻¹' wordCylinder (boundedPrefixWord p n ω (m - 1) ++ [toSchneiderSymbol s])
      have hsub : moranIntersectingPieces p n r x ⊆ Finset.univ.image f := by
        intro R hR
        rw [mem_moranIntersectingPieces_iff] at hR
        obtain ⟨hR_mem, y, hyR, hy_ball⟩ := hR
        obtain ⟨ω₀, rfl⟩ := (mem_moranCover_iff p n).mp hR_mem
        let ω' := (boundedSymHomeomorph p n).symm y
        have hy_eq : boundedSymHomeomorph p n ω' = y :=
          (boundedSymHomeomorph p n).apply_symm_apply y
        have hR_eq := (moranStopTime_eq_of_mem_moranPiece p n (hy_eq.symm ▸ hyR)).2
        rw [← hR_eq]
        let m' := moranStopTime p n r ω'
        have hm'_spec := moranStopTime_spec p n hr0 hr1 ω'
        have hy_ball' : y.1 ∈ Metric.ball x.1 r := hy_ball
        have hball_eq : Metric.ball y.1 r = Metric.ball x.1 r :=
          (IsUltrametricDist.ball_eq_of_mem hy_ball').symm
        have hy_in_x : y.1 ∈ wordCylinder (boundedPrefixWord p n ω (m - 1)) :=
          (wordCylinder_moranStopTime_subset_ball_and_subset p n hr0 hr1 ω).2
            (hx_eq.symm ▸ hy_ball')
        have hx_in_y : x.1 ∈ wordCylinder (boundedPrefixWord p n ω' (m' - 1)) :=
          (wordCylinder_moranStopTime_subset_ball_and_subset p n hr0 hr1 ω').2
            (by rw [hy_eq, hball_eq]; exact Metric.mem_ball_self hr0)
        have hm_not_le : ¬ (m ≤ m' - 1) := fun hle ↦ by
          have hx_take : x.1 ∈ wordCylinder (boundedPrefixWord p n ω' m) := by
            rw [← take_boundedPrefixWord p n hle]
            exact wordCylinder_subset_take _ m hx_in_y
          have hx_self : x.1 ∈ wordCylinder (boundedPrefixWord p n ω m) :=
            hx_eq ▸ boundedSymHomeomorph_mem_wordCylinder p n ω m
          have hw_eq : boundedPrefixWord p n ω' m = boundedPrefixWord p n ω m := by
            by_contra hne
            exact Set.disjoint_left.mp (disjoint_wordCylinder_of_length_eq (by simp) hne)
              hx_take hx_self
          have hsum_le : wordSumA (boundedPrefixWord p n ω m) ≤
              wordSumA (boundedPrefixWord p n ω' (m' - 1)) :=
            hw_eq ▸ wordSumA_boundedPrefixWord_mono p n hle
          linarith [hm_spec.2.1, hm'_spec.2.2,
            zpow_le_zpow_right₀ hp1.le (show -(wordSumA (boundedPrefixWord p n ω' (m' - 1)) : ℤ) ≤
              -(wordSumA (boundedPrefixWord p n ω m) : ℤ) by omega)]
        have hm'_not_le : ¬ (m' ≤ m - 1) := fun hle ↦ by
          have hy_take : y.1 ∈ wordCylinder (boundedPrefixWord p n ω m') := by
            rw [← take_boundedPrefixWord p n hle]
            exact wordCylinder_subset_take _ m' hy_in_x
          have hy_self : y.1 ∈ wordCylinder (boundedPrefixWord p n ω' m') :=
            hy_eq ▸ boundedSymHomeomorph_mem_wordCylinder p n ω' m'
          have hw_eq : boundedPrefixWord p n ω m' = boundedPrefixWord p n ω' m' := by
            by_contra hne
            exact Set.disjoint_left.mp (disjoint_wordCylinder_of_length_eq (by simp) hne)
              hy_take hy_self
          have hsum_le : wordSumA (boundedPrefixWord p n ω' m') ≤
              wordSumA (boundedPrefixWord p n ω (m - 1)) :=
            hw_eq ▸ wordSumA_boundedPrefixWord_mono p n hle
          linarith [hm'_spec.2.1, hm_spec.2.2,
            zpow_le_zpow_right₀ hp1.le (show -(wordSumA (boundedPrefixWord p n ω (m - 1)) : ℤ) ≤
              -(wordSumA (boundedPrefixWord p n ω' m') : ℤ) by omega)]
        have hmm' : m' = m := by have := hm_spec.1; have := hm'_spec.1; omega
        have hw_prev : boundedPrefixWord p n ω' (m - 1) = boundedPrefixWord p n ω (m - 1) := by
          have hy_self : y.1 ∈ wordCylinder (boundedPrefixWord p n ω' (m - 1)) :=
            hy_eq ▸ boundedSymHomeomorph_mem_wordCylinder p n ω' (m - 1)
          by_contra hne
          exact Set.disjoint_left.mp (disjoint_wordCylinder_of_length_eq (by simp) hne)
            hy_self hy_in_x
        refine Finset.mem_image.mpr ⟨ω'.1 (m - 1), Finset.mem_univ _, ?_⟩
        have hm_succ : m' = (m - 1) + 1 := by have := hm_spec.1; omega
        rw [moranPiece_def, show moranStopTime p n r ω' = (m - 1) + 1 from hm_succ,
          boundedPrefixWord_succ, hw_prev]
      exact (Finset.card_le_card hsub).trans
        (Finset.card_image_le.trans (by rw [Finset.card_univ, card_boundedSymbol]))
    · have hnot : ¬ (0 < r ∧ r ≤ 1) := fun h ↦ hr1 h.2
      have hsub : moranIntersectingPieces p n r x ⊆ {Set.univ} := by
        intro R hR
        obtain ⟨ω, rfl⟩ :=
          (mem_moranCover_iff p n).mp ((mem_moranIntersectingPieces_iff p n).mp hR).1
        simp [moranPiece_def, moranStopTime_of_not_Ioc p n hnot]
      have h1 : 1 ≤ n * (p - 1) :=
        Nat.mul_le_mul hn (Nat.le_sub_one_of_lt hp.out.one_lt)
      exact (Finset.card_le_card hsub).trans ((Finset.card_singleton _).le.trans h1)

end MoranCover

/-! ### 3. Master Gibbs Pointwise-Dimension Theorem and Dimension Bridges -/

section GibbsPointwiseDim

private lemma hasPointwiseDim_iff_tendsto_log_div_log {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {x : X}
    (hpos : ∀ r : ℝ, 0 < r → r ≤ 1 → ν (Metric.ball x r) ≠ 0) (α : ℝ) :
    HasPointwiseDim ν x α ↔
      Tendsto (fun r : ℝ ↦ Real.log (ν.real (Metric.ball x r)) / Real.log r) (𝓝[>] 0) (𝓝 α) := by
  rw [hasPointwiseDim_iff]
  have hev_nonneg : ∀ᶠ r : ℝ in 𝓝[>] 0,
      0 ≤ Real.log (ν.real (Metric.ball x r)) / Real.log r := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r ⟨hr0, hr1⟩
    have h0 : 0 < ν.real (Metric.ball x r) :=
      ENNReal.toReal_pos (hpos r hr0 hr1.le) (measure_ne_top ν _)
    have h1 : ν.real (Metric.ball x r) ≤ 1 := by
      simp [Measure.real, ENNReal.toReal_le_of_le_ofReal zero_le_one, prob_le_one]
    exact div_nonneg_of_nonpos (Real.log_nonpos h0.le h1) (Real.log_neg hr0 hr1).le
  constructor
  · rintro ⟨hα0, hlo, hhi⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hfin : ∃ r₀ > 0, ν (Metric.ball x r₀) < ⊤ := ⟨1, zero_lt_one, measure_lt_top ν _⟩
    have h_lo := (ofReal_le_lowerPointwiseDim_iff hfin α).mp hlo.ge (α - ε / 2) (by linarith)
    have h_hi := (upperPointwiseDim_le_ofReal_iff hα0).mp hhi.le (α + ε / 2) (by linarith)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one, h_lo, h_hi] with r ⟨hr0, hr1⟩ hm_le hm_ge
    have hlogr : Real.log r < 0 := Real.log_neg hr0 hr1
    have h0 : 0 < ν.real (Metric.ball x r) :=
      ENNReal.toReal_pos (hpos r hr0 hr1.le) (measure_ne_top ν _)
    have hle_real : ν.real (Metric.ball x r) ≤ r ^ (α - ε / 2) := by
      simpa [Measure.real, ENNReal.toReal_ofReal (Real.rpow_pos_of_pos hr0 _).le] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hm_le
    have hge_real : r ^ (α + ε / 2) ≤ ν.real (Metric.ball x r) := by
      simpa [Measure.real, ENNReal.toReal_ofReal (Real.rpow_pos_of_pos hr0 _).le] using
        ENNReal.toReal_mono (measure_ne_top ν _) hm_ge
    have hq1 : α - ε / 2 ≤ Real.log (ν.real (Metric.ball x r)) / Real.log r :=
      (le_div_iff_of_neg hlogr).mpr ((Real.log_le_log h0 hle_real).trans_eq (Real.log_rpow hr0 _))
    have hq2 : Real.log (ν.real (Metric.ball x r)) / Real.log r ≤ α + ε / 2 :=
      (div_le_iff_of_neg hlogr).mpr
        ((Real.log_rpow hr0 _).symm.trans_le (Real.log_le_log (Real.rpow_pos_of_pos hr0 _)
          hge_real))
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  · intro htend
    have hα0 : 0 ≤ α := ge_of_tendsto htend hev_nonneg
    have hratio : (fun r ↦ pointwiseDimRatio ν x r) =ᶠ[𝓝[>] 0]
        fun r ↦ ENNReal.ofReal (Real.log (ν.real (Metric.ball x r)) / Real.log r) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r ⟨hr0, hr1⟩
      exact pointwiseDimRatio_of_ne_zero_of_ne_top (hpos r hr0 hr1.le) (measure_ne_top ν _)
    have ht_enn : Tendsto (fun r ↦ pointwiseDimRatio ν x r) (𝓝[>] 0) (𝓝 (ENNReal.ofReal α)) :=
      ((ENNReal.continuous_ofReal.tendsto α).comp htend).congr' hratio.symm
    exact ⟨hα0, ht_enn.liminf_eq, ht_enn.limsup_eq⟩

variable (p : ℕ) [hp : Fact p.Prime]

/-- **Master Gibbs Pointwise-Dimension Theorem**: for $1 \le n$, $0 < \theta < 1$, and any
$\theta$-Hölder symbolic potential $\zeta$ on `OneSidedMarkovSpace (FullRel (BoundedSymbol p n))`,
its ambient equilibrium pushforward $\nu = (\pi_n)_* \mu_\zeta$ has pointwise dimension $\alpha$ at
$\pi_n(\omega)$ if and only if $(m P_n(\zeta) - S_m \zeta(\omega)) / S_m \log(\psi \circ \pi_n)$
converges to $\alpha$ as $m \to \infty$ (with $\alpha \ge 0$ automatic). -/
theorem hasPointwiseDim_gibbs_iff {n : ℕ} (hn : 1 ≤ n) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {ζ : OneSidedMarkovSpace (FullRel (BoundedSymbol p n)) → ℝ} (hζ : IsOneSidedHolder θ ζ)
    (ω : OneSidedMarkovSpace (FullRel (BoundedSymbol p n))) (α : ℝ) :
    HasPointwiseDim
      (((boundedSymEquilibrium p n ζ).map (boundedSymMeasurableEquiv p n)).map Subtype.val)
      (boundedSymHomeomorph p n ω).1 α ↔
    Tendsto (fun m : ℕ ↦
      ((m : ℝ) * sftTopologicalPressure (FullRel (BoundedSymbol p n)) ζ -
        birkhoffSum (oneSidedMarkovShift (FullRel (BoundedSymbol p n))) ζ m ω) /
      birkhoffSum (oneSidedMarkovShift (FullRel (BoundedSymbol p n))) (boundedLogPsi p n) m ω)
      atTop (𝓝 α) := by
  have : Nonempty (BoundedSymbol p n) := nonempty_boundedSymbol p hn
  obtain ⟨⟨hμ_prob, hμ_mp, hμ_fe⟩, _⟩ := boundedSymEquilibrium_spec p hn hθ0 hθ1 hζ
  set μ := boundedSymEquilibrium p n ζ
  set ν := (μ.map (boundedSymMeasurableEquiv p n)).map Subtype.val
  have hν_prob : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply measurable_subtype_coe .univ, Set.preimage_univ,
      Measure.map_apply (boundedSymMeasurableEquiv p n).measurable .univ, Set.preimage_univ,
      measure_univ]⟩
  set σ := oneSidedMarkovShift (FullRel (BoundedSymbol p n))
  set P := sftTopologicalPressure (FullRel (BoundedSymbol p n)) ζ
  set x := (boundedSymHomeomorph p n ω).1
  obtain ⟨C, hC1, hGibbs⟩ := exists_gibbs_cylinder_bounds hθ0 hθ1 hζ hμ_mp hμ_fe
  have hC_pos : 0 < C := zero_lt_one.trans_le hC1
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
  have hlogp : 0 < Real.log p := Real.log_pos hp1
  let A (m : ℕ) : ℝ := (m : ℝ) * P - birkhoffSum σ ζ m ω
  let B (m : ℕ) : ℝ := birkhoffSum σ (boundedLogPsi p n) m ω
  have hB_ge (m : ℕ) : (m : ℝ) * Real.log p ≤ B m := by
    dsimp only [B]; rw [← wordSumA_boundedPrefixWord_mul_log]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_wordSumA_boundedPrefixWord p n ω m))
      hlogp.le
  have hB_pos {m : ℕ} (hm : 1 ≤ m) : 0 < B m :=
    (mul_pos (Nat.cast_pos.mpr hm) hlogp).trans_le (hB_ge m)
  have hcyl_bounds (m : ℕ) :
      -Real.log C - A m ≤
          Real.log (μ.real (oneSidedCylinder (FullRel (BoundedSymbol p n))
            (fun i : Fin m ↦ ω.1 i.1))) ∧
        Real.log (μ.real (oneSidedCylinder (FullRel (BoundedSymbol p n))
          (fun i : Fin m ↦ ω.1 i.1))) ≤ Real.log C - A m := by
    have hmem : ω ∈ oneSidedCylinder (FullRel (BoundedSymbol p n)) (fun i : Fin m ↦ ω.1 i.1) :=
      mem_oneSidedCylinder_iff.mpr fun _ ↦ rfl
    obtain ⟨hlo, hhi⟩ := hGibbs m (fun i : Fin m ↦ ω.1 i.1) ω hmem
    have hexp_eq : birkhoffSum σ ζ m ω - (m : ℝ) * P = -A m := by simp [A]
    rw [hexp_eq] at hlo hhi
    have hlo' := (le_div_iff₀ (Real.exp_pos _)).mp hlo
    have hhi' := (div_le_iff₀ (Real.exp_pos _)).mp hhi
    have hm_pos : 0 < μ.real (oneSidedCylinder _ (fun i : Fin m ↦ ω.1 i.1)) :=
      lt_of_lt_of_le (mul_pos (inv_pos.mpr hC_pos) (Real.exp_pos _)) hlo'
    refine ⟨?_, ?_⟩
    · have := Real.log_le_log (mul_pos (inv_pos.mpr hC_pos) (Real.exp_pos _)) hlo'
      rwa [Real.log_mul (inv_ne_zero hC_pos.ne') (Real.exp_pos _).ne', Real.log_inv,
        Real.log_exp] at this
    · have := Real.log_le_log hm_pos hhi'
      rwa [Real.log_mul hC_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at this
  have hball_pos : ∀ r : ℝ, 0 < r → r ≤ 1 → ν (Metric.ball x r) ≠ 0 := fun r hr0 hr1 h0 ↦ by
    have hsand := (measure_ball_moranStopTime_sandwich p n μ hr0 hr1 ω).1
    rw [h0, nonpos_iff_eq_zero] at hsand
    have hc_pos := cylinder_measureReal_pos hθ0 hθ1 hζ hμ_mp hμ_fe
      (fun i : Fin (moranStopTime p n r ω) ↦ ω.1 i.1)
    simp [Measure.real, hsand] at hc_pos
  rw [hasPointwiseDim_iff_tendsto_log_div_log hball_pos]
  let Mζ := oneSidedSupNorm ζ + |P|
  have hMζ0 : 0 ≤ Mζ := add_nonneg (oneSidedSupNorm_nonneg ζ) (abs_nonneg P)
  have hA_step {m : ℕ} (hm : 1 ≤ m) : |A (m - 1) - A m| ≤ Mζ := by
    have hAm_succ : ∀ k, A (k + 1) - A k = P - ζ (σ^[k] ω) := fun k ↦ by
      simp only [A, Nat.cast_add, Nat.cast_one, birkhoffSum_succ_apply]; ring
    have hm_eq : m = (m - 1) + 1 := by omega
    have h1 : A m - A (m - 1) = P - ζ (σ^[m - 1] ω) := by
      simpa [← hm_eq] using hAm_succ (m - 1)
    rw [abs_sub_comm, h1]
    have h2 : |P - ζ (σ^[m - 1] ω)| ≤ |P| + |ζ (σ^[m - 1] ω)| := abs_sub _ _
    have h3 : |ζ (σ^[m - 1] ω)| ≤ oneSidedSupNorm ζ :=
      abs_apply_le_oneSidedSupNorm hζ (σ^[m - 1] ω)
    linarith [show Mζ = oneSidedSupNorm ζ + |P| from rfl]
  have hAB_bdd {m : ℕ} (hm : 1 ≤ m) : |A m / B m| ≤ Mζ / Real.log p := by
    have hAm : |A m| ≤ (m : ℝ) * Mζ := by
      have hsum_le : |birkhoffSum σ ζ m ω| ≤ (m : ℝ) * oneSidedSupNorm ζ := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        simpa using Finset.sum_le_sum (s := Finset.range m) fun k _ ↦
          abs_apply_le_oneSidedSupNorm hζ (σ^[k] ω)
      have htri : |A m| ≤ |(m : ℝ) * P| + |birkhoffSum σ ζ m ω| := abs_sub _ _
      have hmP : |(m : ℝ) * P| = (m : ℝ) * |P| := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
      linarith [show (m : ℝ) * |P| + (m : ℝ) * oneSidedSupNorm ζ = (m : ℝ) * Mζ by ring]
    rw [abs_div, abs_of_pos (hB_pos hm)]
    calc |A m| / B m ≤ ((m : ℝ) * Mζ) / ((m : ℝ) * Real.log p) :=
          div_le_div₀ (mul_nonneg (Nat.cast_nonneg m) hMζ0) hAm
            (mul_pos (Nat.cast_pos.mpr hm) hlogp) (hB_ge m)
      _ = Mζ / Real.log p := mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (by omega))
  constructor
  · intro htend_r
    let rseq (m : ℕ) : ℝ := (p : ℝ) ^ (-(wordSumA (boundedPrefixWord p n ω m) : ℤ))
    have hr_tend : Tendsto rseq atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall fun m ↦ zpow_pos hp0 _)
      have h0 : Tendsto (fun m : ℕ ↦ ((p : ℝ)⁻¹) ^ m) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hp0.le) (inv_lt_one_of_one_lt₀ hp1)
      refine squeeze_zero (fun m ↦ (zpow_pos hp0 _).le) (fun m ↦ ?_) h0
      rw [inv_pow, ← zpow_natCast, ← zpow_neg]
      exact zpow_le_zpow_right₀ hp1.le (by have := le_wordSumA_boundedPrefixWord p n ω m; omega)
    have hseq := htend_r.comp hr_tend
    have herr : Tendsto (fun m : ℕ ↦ Real.log C / ((m : ℝ) * Real.log p)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv, mul_assoc] using
        (tendsto_const_nhds (x := Real.log C / Real.log p)).div_atTop tendsto_natCast_atTop_atTop
    have hdiff_zero : Tendsto (fun m : ℕ ↦
        Real.log (ν.real (Metric.ball x (rseq m))) / Real.log (rseq m) - A m / B m)
        atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ herr)
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hball_eq : Metric.ball x (rseq m) = wordCylinder (boundedPrefixWord p n ω m) :=
        (wordCylinder_eq_ball (boundedSymHomeomorph_mem_wordCylinder p n ω m)).symm
      have hν_eq : ν.real (Metric.ball x (rseq m)) =
          μ.real (oneSidedCylinder (FullRel (BoundedSymbol p n)) (fun i : Fin m ↦ ω.1 i.1)) := by
        rw [hball_eq]; exact ambient_measureReal_wordCylinder_boundedPrefixWord p n μ ω m
      have hlog_r : Real.log (rseq m) = -B m := by
        rw [Real.log_zpow, Int.cast_neg, Int.cast_natCast, neg_mul,
          wordSumA_boundedPrefixWord_mul_log]
      rw [Real.norm_eq_abs, hν_eq, hlog_r, div_neg, ← neg_div, ← sub_div,
        abs_div, abs_of_pos (hB_pos hm)]
      have hnum : |-Real.log (μ.real (oneSidedCylinder _ (fun i : Fin m ↦ ω.1 i.1))) - A m| ≤
          Real.log C := by
        rw [abs_le]; obtain ⟨h1, h2⟩ := hcyl_bounds m; constructor <;> linarith
      exact div_le_div₀ (Real.log_nonneg hC1) hnum (mul_pos (Nat.cast_pos.mpr hm) hlogp) (hB_ge m)
    simpa using hseq.sub hdiff_zero
  · intro htend_m
    have hcomp := htend_m.comp (tendsto_moranStopTime_atTop p n ω)
    let K : ℝ := Real.log C + Mζ + (Mζ / Real.log p) * ((n : ℝ) * Real.log p)
    have herr : Tendsto (fun r : ℝ ↦ K / (-Real.log r)) (𝓝[>] 0) (𝓝 0) :=
      (tendsto_const_nhds (x := K)).div_atTop
        (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
    have hdiff_zero : Tendsto (fun r : ℝ ↦
        Real.log (ν.real (Metric.ball x r)) / Real.log r -
          A (moranStopTime p n r ω) / B (moranStopTime p n r ω)) (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ herr)
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r ⟨hr0, hr1⟩
      set m := moranStopTime p n r ω
      obtain ⟨hm1, _, _⟩ := moranStopTime_spec p n hr0 hr1.le ω
      obtain ⟨hB_gt, hB_le⟩ := birkhoffSum_boundedLogPsi_moranStopTime_bounds p n hr0 hr1.le ω
      obtain ⟨hs1, hs2⟩ := measure_ball_moranStopTime_sandwich p n μ hr0 hr1.le ω
      have hs1_r : μ.real (oneSidedCylinder _ (fun i : Fin m ↦ ω.1 i.1)) ≤
          ν.real (Metric.ball x r) := ENNReal.toReal_mono (measure_ne_top ν _) hs1
      have hs2_r : ν.real (Metric.ball x r) ≤
          μ.real (oneSidedCylinder _ (fun i : Fin (m - 1) ↦ ω.1 i.1)) :=
        ENNReal.toReal_mono (measure_ne_top μ _) hs2
      have hc_pos := cylinder_measureReal_pos hθ0 hθ1 hζ hμ_mp hμ_fe (fun i : Fin m ↦ ω.1 i.1)
      have hu_lo := (hcyl_bounds m).1.trans (Real.log_le_log hc_pos hs1_r)
      have hu_hi := (Real.log_le_log (hc_pos.trans_le hs1_r) hs2_r).trans (hcyl_bounds (m - 1)).2
      set u := -Real.log (ν.real (Metric.ball x r))
      set v := -Real.log r
      have hv_pos : 0 < v := neg_pos.mpr (Real.log_neg hr0 hr1)
      have huA : |u - A m| ≤ Real.log C + Mζ := by
        have hst := abs_le.mp (hA_step hm1)
        rw [abs_le]; constructor <;> linarith
      have hvB : |B m - v| ≤ (n : ℝ) * Real.log p := by
        rw [abs_le]; constructor <;> linarith [mul_nonneg (Nat.cast_nonneg n) hlogp.le]
      have hid : Real.log (ν.real (Metric.ball x r)) / Real.log r - A m / B m =
          (u - A m) / v + (A m / B m) * ((B m - v) / v) := by
        have hBm0 : B m ≠ 0 := (hB_pos hm1).ne'
        have hv0 : v ≠ 0 := hv_pos.ne'
        have hr_eq : Real.log (ν.real (Metric.ball x r)) / Real.log r = u / v := by
          simp [u, v, neg_div_neg_eq]
        rw [hr_eq]; field_simp; ring
      rw [Real.norm_eq_abs, hid]
      have hterm1 : |(u - A m) / v| ≤ (Real.log C + Mζ) / v := by
        rw [abs_div, abs_of_pos hv_pos]
        exact div_le_div_of_nonneg_right huA hv_pos.le
      have hterm2 : |(A m / B m) * ((B m - v) / v)| ≤
          (Mζ / Real.log p) * (((n : ℝ) * Real.log p) / v) := by
        rw [abs_mul, abs_div (B m - v), abs_of_pos hv_pos]
        exact mul_le_mul (hAB_bdd hm1) (div_le_div_of_nonneg_right hvB hv_pos.le)
          (div_nonneg (abs_nonneg _) hv_pos.le) (div_nonneg hMζ0 hlogp.le)
      calc |(u - A m) / v + (A m / B m) * ((B m - v) / v)|
          ≤ |(u - A m) / v| + |(A m / B m) * ((B m - v) / v)| := abs_add_le _ _
        _ ≤ (Real.log C + Mζ) / v + (Mζ / Real.log p) * (((n : ℝ) * Real.log p) / v) :=
            add_le_add hterm1 hterm2
        _ = K / v := by simp only [K]; ring
    have hsum := hcomp.add hdiff_zero
    rw [add_zero] at hsum
    exact hsum.congr fun r ↦ by dsimp only [Function.comp_apply, A, B]; ring

/-- Any point $x \notin p\mathbb{Z}_{p,n} \setminus F$ (in particular any finite-expansion point
$x \in p\mathbb{Z}_{p,n} \cap F$) has lower pointwise dimension `⊤` for every measure supported on
`↥(boundedValSet p n \ finiteExpansionSet p)`. -/
theorem lowerPointwiseDim_map_subtype_eq_top_of_notMem {n : ℕ}
    (μ₀ : Measure ↥(boundedValSet p n \ finiteExpansionSet p))
    {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])} (hx : x ∉ boundedValSet p n \ finiteExpansionSet p) :
    lowerPointwiseDim (μ₀.map Subtype.val) x = ⊤ := by
  obtain ⟨r₀, hr₀, hsub⟩ :=
    Metric.isOpen_iff.mp (isClosed_boundedValSet_sdiff p n).isOpen_compl x hx
  have hev : (fun r ↦ pointwiseDimRatio (μ₀.map Subtype.val) x r) =ᶠ[𝓝[>] 0] fun _ ↦ ⊤ := by
    filter_upwards [Ioo_mem_nhdsGT hr₀] with r ⟨_, hrr₀⟩
    have hemp : (Subtype.val : ↥(boundedValSet p n \ finiteExpansionSet p) →
        ↥(IsLocalRing.maximalIdeal ℤ_[p])) ⁻¹' Metric.ball x r = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ hsub (Metric.ball_subset_ball hrr₀.le hz) z.2
    have h0 : (μ₀.map Subtype.val) (Metric.ball x r) = 0 := by
      rw [Measure.map_apply measurable_subtype_coe Metric.isOpen_ball.measurableSet, hemp,
        measure_empty]
    exact pointwiseDimRatio_of_measure_eq_zero h0
  rw [lowerPointwiseDim_def, Filter.liminf_congr hev, Filter.liminf_const]

/-- Consequently, no point $x \notin p\mathbb{Z}_{p,n} \setminus F$ admits a finite real pointwise
dimension for `μ₀.map Subtype.val`. -/
theorem not_hasPointwiseDim_map_subtype_of_notMem {n : ℕ}
    (μ₀ : Measure ↥(boundedValSet p n \ finiteExpansionSet p))
    {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])} (hx : x ∉ boundedValSet p n \ finiteExpansionSet p)
    (α : ℝ) :
    ¬ HasPointwiseDim (μ₀.map Subtype.val) x α := by
  rw [hasPointwiseDim_iff, lowerPointwiseDim_map_subtype_eq_top_of_notMem p μ₀ hx]
  exact fun ⟨_, h, _⟩ ↦ ENNReal.ofReal_ne_top h.symm

/-- Lower Hausdorff dimension bound from lower pointwise dimension on a positive-measure set. -/
theorem ofReal_le_dimH_of_lowerPointwiseDim {E : Set ↥(IsLocalRing.maximalIdeal ℤ_[p])}
    {ν : Measure ↥(IsLocalRing.maximalIdeal ℤ_[p])} [IsFiniteMeasure ν] {s : ℝ}
    (hνE : ν E ≠ 0) (hdim : ∀ x ∈ E, ENNReal.ofReal s ≤ lowerPointwiseDim ν x) :
    ENNReal.ofReal s ≤ dimH E := by
  by_cases hs : 0 < s
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    by_cases hεs : (ε : ℝ) < s
    · have hle : ENNReal.ofReal (s - (ε : ℝ)) ≤ dimH E :=
        ofReal_le_dimH_of_eventually_measure_ball_le hνE fun x hx ↦
          (ofReal_le_lowerPointwiseDim_iff ⟨1, zero_lt_one, measure_lt_top ν _⟩ s).mp
            (hdim x hx) (s - (ε : ℝ)) (sub_lt_self s (NNReal.coe_pos.mpr hε))
      calc ENNReal.ofReal s = ENNReal.ofReal ((s - (ε : ℝ)) + (ε : ℝ)) := by congr 1; ring
        _ = ENNReal.ofReal (s - (ε : ℝ)) + (ε : ℝ≥0∞) := by
            rw [ENNReal.ofReal_add (sub_nonneg.mpr hεs.le) ε.coe_nonneg, ENNReal.ofReal_coe_nnreal]
        _ ≤ dimH E + (ε : ℝ≥0∞) := by gcongr
    · exact (by simpa [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal (not_lt.mp hεs) :
        ENNReal.ofReal s ≤ (ε : ℝ≥0∞)).trans le_add_self
  · simp [ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hs)]

/-- Upper Hausdorff dimension bound on $S \subseteq p\mathbb{Z}_p \setminus F$ from upper pointwise
dimension via `dimH_le_of_prefix_wordCylinder_measure`. -/
theorem dimH_le_of_upperPointwiseDim_le {S : Set ↥(IsLocalRing.maximalIdeal ℤ_[p])}
    (hS : S ⊆ (finiteExpansionSet p)ᶜ)
    (ν : Measure ↥(IsLocalRing.maximalIdeal ℤ_[p])) [IsFiniteMeasure ν] {s : ℝ} (hs : 0 ≤ s)
    (hdim : ∀ x ∈ S, upperPointwiseDim ν x ≤ ENNReal.ofReal s) :
    dimH S ≤ ENNReal.ofReal s := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  let t : ℝ := s + (ε : ℝ)
  have ht_gt : s < t := lt_add_of_pos_right s (NNReal.coe_pos.mpr hε)
  have ht0 : 0 ≤ t := hs.trans ht_gt.le
  have hle : dimH S ≤ ENNReal.ofReal t := by
    refine dimH_le_of_prefix_wordCylinder_measure hS ν ht0 fun x hxS M ↦ ?_
    let ω := (codingHomeomorph p).symm ⟨x, hS hxS⟩
    let w (m : ℕ) := List.ofFn fun i : Fin m ↦ ω i.1
    let rseq (m : ℕ) : ℝ := (p : ℝ) ^ (-(wordSumA (w m) : ℤ))
    have hr_tend : Tendsto rseq atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall fun m ↦ zpow_pos hp0 _)
      refine squeeze_zero (fun m ↦ (zpow_pos hp0 _).le) (fun m ↦ ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hp0.le) (inv_lt_one_of_one_lt₀ hp1))
      rw [inv_pow, ← zpow_natCast, ← zpow_neg]
      have hlen : m ≤ wordSumA (w m) := by simpa [w] using length_le_wordSumA (w m)
      exact zpow_le_zpow_right₀ hp1.le (by omega)
    have hev := hr_tend.eventually ((upperPointwiseDim_le_ofReal_iff hs).mp (hdim x hxS) t ht_gt)
    obtain ⟨m, hmr, hmM⟩ := (hev.and (eventually_ge_atTop M)).exists
    refine ⟨m, hmM, ?_⟩
    have hball : wordCylinder (w m) = Metric.ball x (rseq m) :=
      wordCylinder_eq_ball (mem_wordCylinder_prefix_symm ⟨x, hS hxS⟩ m)
    have hmr' : ENNReal.ofReal (rseq m ^ t) ≤ ν (Metric.ball x (rseq m)) := hmr
    have hmr_real : rseq m ^ t ≤ ν.real (wordCylinder (w m)) := by
      have hle_tr := ENNReal.toReal_mono (measure_ne_top ν _) hmr'
      rwa [ENNReal.toReal_ofReal (Real.rpow_pos_of_pos (zpow_pos hp0 _) t).le, ← hball,
        ← Measure.real_def] at hle_tr
    have hdiam_le : Metric.diam (wordCylinder (w m)) ≤ rseq m := by
      rw [diam_wordCylinder]
      exact zpow_le_zpow_right₀ hp1.le (by omega)
    exact (Real.rpow_le_rpow Metric.diam_nonneg hdiam_le ht0).trans hmr_real
  exact hle.trans_eq (by rw [ENNReal.ofReal_add hs ε.coe_nonneg, ENNReal.ofReal_coe_nnreal])

end GibbsPointwiseDim

/-! ### 4. Bowen's Hausdorff Dimension Formula (Lemma 3.1) and $p = 2, n = 1$ Witness -/

section BowenFormula
variable (p : ℕ) [hp : Fact p.Prime]

private lemma strictAnti_bowen_sum {n : ℕ} (hn : 1 ≤ n) :
    StrictAnti (fun s : ℝ ↦ ∑ k ∈ Finset.Icc 1 n, (p : ℝ) ^ (-(k : ℝ) * s)) := by
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
  intro s₁ s₂ hs
  refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_Icc.mpr hn) fun k hk ↦ ?_
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr ((Finset.mem_Icc.mp hk).1)
  exact Real.rpow_lt_rpow_of_exponent_lt hp1 (by nlinarith)

private lemma continuous_bowen_sum (n : ℕ) :
    Continuous (fun s : ℝ ↦ ∑ k ∈ Finset.Icc 1 n, (p : ℝ) ^ (-(k : ℝ) * s)) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  induction n with
  | zero => simp [continuous_const]
  | succ m ih =>
    have hfn : (fun s : ℝ ↦ ∑ k ∈ Finset.Icc 1 (m + 1), (p : ℝ) ^ (-(k : ℝ) * s)) =
        fun s : ℝ ↦ (∑ k ∈ Finset.Icc 1 m, (p : ℝ) ^ (-(k : ℝ) * s)) +
          (p : ℝ) ^ (-((m + 1 : ℕ) : ℝ) * s) :=
      funext fun s ↦ Finset.sum_Icc_succ_top (Nat.le_add_left 1 m) _
    rw [hfn]
    exact ih.add (continuous_const.rpow (continuous_const.mul continuous_id) fun _ ↦ Or.inl hp0.ne')

private lemma bowen_sum_at_one (n : ℕ) :
    ((p : ℝ) - 1) * (∑ k ∈ Finset.Icc 1 n, (p : ℝ) ^ (-(k : ℝ) * 1)) =
      1 - ((p : ℝ)⁻¹) ^ n := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), mul_add, ih]
    have hpow : (p : ℝ) ^ (-((m + 1 : ℕ) : ℝ) * 1) = ((p : ℝ)⁻¹) ^ (m + 1) := by
      rw [mul_one, Real.rpow_neg hp0.le, Real.rpow_natCast, inv_pow]
    rw [hpow, pow_succ]
    have hp_inv : (p : ℝ) * (p : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hp0.ne'
    calc 1 - ((p : ℝ)⁻¹) ^ m + ((p : ℝ) - 1) * (((p : ℝ)⁻¹) ^ m * (p : ℝ)⁻¹)
        = 1 - ((p : ℝ)⁻¹) ^ m + ((p : ℝ) * (p : ℝ)⁻¹) * ((p : ℝ)⁻¹) ^ m -
            ((p : ℝ)⁻¹) ^ m * (p : ℝ)⁻¹ := by ring
      _ = 1 - ((p : ℝ)⁻¹) ^ m * (p : ℝ)⁻¹ := by rw [hp_inv]; ring

/-- Existence, uniqueness, `[0, 1]` bounds, and strict-positivity criterion for the Bowen root
$\tilde{s}$ solving $\sum_{k=1}^n p^{-k\tilde{s}} = 1/(p - 1)$ when $1 \le n$. -/
theorem existsUnique_bowen_sum_eq {n : ℕ} (hn : 1 ≤ n) :
    ∃! s : ℝ, (∑ k ∈ Finset.Icc 1 n, (p : ℝ) ^ (-(k : ℝ) * s)) = 1 / ((p : ℝ) - 1) ∧
      0 ≤ s ∧ s ≤ 1 ∧ (0 < s ↔ 2 ≤ n * (p - 1)) := by
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
  have hp_sub : 0 < (p : ℝ) - 1 := sub_pos.mpr hp1
  let f : ℝ → ℝ := fun s ↦ ∑ k ∈ Finset.Icc 1 n, (p : ℝ) ^ (-(k : ℝ) * s)
  have hanti := strictAnti_bowen_sum p hn
  have hcont := continuous_bowen_sum p n
  have hf0 : f 0 = (n : ℝ) := by
    simp only [f, mul_zero, Real.rpow_zero, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
    exact_mod_cast (show n + 1 - 1 = n by omega)
  have hf0_ge : 1 / ((p : ℝ) - 1) ≤ f 0 := by
    rw [hf0]
    have hp2 : (1 : ℝ) ≤ (p : ℝ) - 1 := by
      have : (2 : ℝ) ≤ p := Nat.ofNat_le_cast.mpr hp.out.two_le; linarith
    exact ((div_le_one hp_sub).mpr hp2).trans (Nat.one_le_cast.mpr hn)
  have hf1_lt : f 1 < 1 / ((p : ℝ) - 1) := by
    rw [lt_div_iff₀ hp_sub, mul_comm, bowen_sum_at_one p n]
    linarith [pow_pos (inv_pos.mpr (zero_lt_one.trans hp1)) n]
  obtain ⟨s₀, ⟨hs₀0, hs₀1⟩, hs₀_eq⟩ := intermediate_value_Icc' zero_le_one hcont.continuousOn
    ⟨hf1_lt.le, hf0_ge⟩
  have hfs₀ : f s₀ = 1 / ((p : ℝ) - 1) := hs₀_eq
  have hpos_iff : 0 < s₀ ↔ 2 ≤ n * (p - 1) := by
    have hlt_iff : 0 < s₀ ↔ f s₀ < f 0 :=
      ⟨fun h ↦ hanti h, fun h ↦ by by_contra hle; exact h.not_ge (hanti.antitone (not_lt.mp hle))⟩
    rw [hlt_iff, hfs₀, hf0, div_lt_iff₀ hp_sub]
    have hcast : ((n * (p - 1) : ℕ) : ℝ) = (n : ℝ) * ((p : ℝ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub hp.out.one_lt.le, Nat.cast_one]
    rw [← hcast]
    refine ⟨fun h ↦ ?_, fun h ↦ by exact_mod_cast (by omega : 1 < n * (p - 1))⟩
    have h1 : 1 < n * (p - 1) := by exact_mod_cast h
    omega
  refine ⟨s₀, ⟨hs₀_eq, hs₀0, hs₀1, hpos_iff⟩,
    fun s₁ hs₁ ↦ hanti.injective (hs₁.1.trans hs₀_eq.symm)⟩

/-- Explicit closed form of `boundedGeomPressure p n s` for $1 \le n$. -/
theorem boundedGeomPressure_eq {n : ℕ} (hn : 1 ≤ n) (s : ℝ) :
    boundedGeomPressure p n s =
      Real.log ((p : ℝ) - 1) + Real.log (∑ k ∈ Finset.Icc 1 n, (p : ℝ) ^ (-(k : ℝ) * s)) := by
  have : Nonempty (BoundedSymbol p n) := nonempty_boundedSymbol p hn
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hp_sub : 0 < (p : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr hp.out.one_lt)
  rw [boundedGeomPressure_eq_sftTopologicalPressure]
  let g0 : BoundedSymbol p n → ℝ := fun a ↦ -s * (((toSchneiderSymbol a).1 : ℕ) * Real.log p)
  have hcoord : ((-s) • boundedLogPsi p n) =
      fun ω : OneSidedMarkovSpace (FullRel (BoundedSymbol p n)) ↦ g0 (ω.1 0) := by
    ext ω; simp [g0, boundedLogPsi_apply]
  rw [hcoord, sftTopologicalPressure_coordZero_fullRel]
  have hprod : (∑ a : BoundedSymbol p n, Real.exp (g0 a)) =
      ((p : ℝ) - 1) * ∑ k ∈ Finset.Icc 1 n, (p : ℝ) ^ (-(k : ℝ) * s) := by
    let eA : {k : ℕ // 1 ≤ k ∧ k ≤ n} ≃ ↥(Finset.Icc 1 n) :=
      Equiv.subtypeEquivRight fun _ ↦ Finset.mem_Icc.symm
    let eB : {b : ℕ // 1 ≤ b ∧ b ≤ p - 1} ≃ ↥(Finset.Icc 1 (p - 1)) :=
      Equiv.subtypeEquivRight fun _ ↦ Finset.mem_Icc.symm
    let eProd : BoundedSymbol p n ≃ ↥(Finset.Icc 1 n) × ↥(Finset.Icc 1 (p - 1)) :=
      Equiv.prodCongr eA eB
    rw [Fintype.sum_equiv eProd _ (fun x : ↥(Finset.Icc 1 n) × ↥(Finset.Icc 1 (p - 1)) ↦
      (p : ℝ) ^ (-(x.1.1 : ℝ) * s)) fun a ↦ by
        have ha : ((eProd a).1 : ℕ) = a.1.1 := rfl
        rw [Real.rpow_def_of_pos hp0]; dsimp only [g0]
        rw [toSchneiderSymbol_fst, ha]; congr 1; ring]
    rw [Fintype.sum_prod_type]
    have hcard : Fintype.card ↥(Finset.Icc 1 (p - 1)) = p - 1 := by
      rw [Fintype.card_coe, Nat.card_Icc]; have := hp.out.two_le; omega
    simp_rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.univ_eq_attach, Finset.sum_attach (Finset.Icc 1 n)
      (fun k : ℕ ↦ (p : ℝ) ^ (-(k : ℝ) * s)), Nat.cast_sub hp.out.one_lt.le, Nat.cast_one]
  have hsum_pos : 0 < ∑ k ∈ Finset.Icc 1 n, (p : ℝ) ^ (-(k : ℝ) * s) :=
    Finset.sum_pos (fun k _ ↦ Real.rpow_pos_of_pos hp0 _) (Finset.nonempty_Icc.mpr hn)
  rw [hprod, Real.log_mul hp_sub.ne' hsum_pos.ne']

/-- Exact Hausdorff dimension equation for `boundedValSet p n \ finiteExpansionSet p`
when $1 \le n$. -/
theorem dimH_boundedValSet_sdiff_spec {n : ℕ} (hn : 1 ≤ n) :
    let s := (dimH (boundedValSet p n \ finiteExpansionSet p)).toReal
    (∑ k ∈ Finset.Icc 1 n, (p : ℝ) ^ (-(k : ℝ) * s)) = 1 / ((p : ℝ) - 1) ∧
      boundedGeomPressure p n s = 0 ∧
      (∀ t : ℝ, (∑ k ∈ Finset.Icc 1 n, (p : ℝ) ^ (-(k : ℝ) * t)) = 1 / ((p : ℝ) - 1) → t = s) ∧
      (0 < s ↔ 2 ≤ n * (p - 1)) := by
  obtain ⟨s₀, ⟨hs₀_sum, hs₀0, _, hs₀_pos⟩, _⟩ := existsUnique_bowen_sum_eq p hn
  have hP0 : boundedGeomPressure p n s₀ = 0 := by
    rw [boundedGeomPressure_eq p hn s₀, hs₀_sum, one_div, Real.log_inv]; ring
  set g : ↥((finiteExpansionSet p)ᶜ) → ℝ := fun x ↦ -s₀ * Real.log (geomPotential p x.1)
  have hζ_eq : boundedPullback p n g = (-s₀) • boundedLogPsi p n := by
    ext ω; simp [g, boundedLogPsi_def, boundedPullback_def]
  have hζ_hol : IsOneSidedHolder (1 / 2 : ℝ) (boundedPullback p n g) :=
    hζ_eq ▸ (isOneSidedHolder_boundedLogPsi p n (by norm_num)).smul (-s₀)
  have hPζ : sftTopologicalPressure (FullRel (BoundedSymbol p n)) (boundedPullback p n g) = 0 := by
    rwa [← boundedPressure_def, ← boundedGeomPressure_def]
  set ν := boundedGeomAmbientEquilibrium p n s₀
  have hν_eq : ν =
      ((boundedSymEquilibrium p n (boundedPullback p n g)).map
        (boundedSymMeasurableEquiv p n)).map Subtype.val := by
    dsimp only [ν]
    rw [boundedGeomAmbientEquilibrium_def, boundedAmbientEquilibrium_def, boundedEquilibrium_def]
  obtain ⟨⟨hμ_prob, _, _⟩, _⟩ := boundedSymEquilibrium_spec p hn (by norm_num) (by norm_num) hζ_hol
  have hν_prob : IsProbabilityMeasure ν :=
    ⟨by rw [hν_eq, Measure.map_apply measurable_subtype_coe .univ, Set.preimage_univ,
      Measure.map_apply (boundedSymMeasurableEquiv p n).measurable .univ, Set.preimage_univ,
      measure_univ]⟩
  have hpt : ∀ x ∈ boundedValSet p n \ finiteExpansionSet p, HasPointwiseDim ν x s₀ := by
    intro x hx
    let ω := (boundedSymHomeomorph p n).symm ⟨x, hx⟩
    have hx_eq : (boundedSymHomeomorph p n ω).1 = x :=
      congrArg Subtype.val ((boundedSymHomeomorph p n).apply_symm_apply ⟨x, hx⟩)
    rw [← hx_eq, hν_eq, hasPointwiseDim_gibbs_iff p hn (by norm_num) (by norm_num) hζ_hol ω s₀, hPζ]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hB_pos : 0 < birkhoffSum (oneSidedMarkovShift (FullRel (BoundedSymbol p n)))
        (boundedLogPsi p n) m ω := by
      rw [← wordSumA_boundedPrefixWord_mul_log]
      exact mul_pos (Nat.cast_pos.mpr (hm.trans (le_wordSumA_boundedPrefixWord p n ω m)))
        (Real.log_pos (Nat.one_lt_cast.mpr hp.out.one_lt))
    have hsum_smul : birkhoffSum (oneSidedMarkovShift (FullRel (BoundedSymbol p n)))
        ((-s₀) • boundedLogPsi p n) m ω =
        -s₀ * birkhoffSum (oneSidedMarkovShift (FullRel (BoundedSymbol p n)))
          (boundedLogPsi p n) m ω := by
      simp [birkhoffSum, Finset.mul_sum]
    rw [hζ_eq, hsum_smul, mul_zero, zero_sub, neg_mul, neg_neg,
      mul_div_cancel_right₀ _ hB_pos.ne']
  have hν_set : ν (boundedValSet p n \ finiteExpansionSet p) = 1 := by
    rw [hν_eq,
      Measure.map_apply measurable_subtype_coe (isClosed_boundedValSet_sdiff p n).measurableSet,
      show (Subtype.val : ↥(boundedValSet p n \ finiteExpansionSet p) → _) ⁻¹'
        (boundedValSet p n \ finiteExpansionSet p) = Set.univ from
        Set.ext fun z ↦ by simp only [Set.mem_preimage, Set.mem_univ, iff_true]; exact z.2,
      Measure.map_apply (boundedSymMeasurableEquiv p n).measurable .univ, Set.preimage_univ,
      measure_univ]
  have hsub_compl : boundedValSet p n \ finiteExpansionSet p ⊆ (finiteExpansionSet p)ᶜ :=
    fun _ hx ↦ hx.2
  have hdim_eq : dimH (boundedValSet p n \ finiteExpansionSet p) = ENNReal.ofReal s₀ :=
    le_antisymm
      (dimH_le_of_upperPointwiseDim_le p hsub_compl ν hs₀0 fun x hx ↦
        (hasPointwiseDim_iff.mp (hpt x hx)).2.2.le)
      (ofReal_le_dimH_of_lowerPointwiseDim p (by rw [hν_set]; exact one_ne_zero)
        fun x hx ↦ (hasPointwiseDim_iff.mp (hpt x hx)).2.1.ge)
  have hs_eq : (dimH (boundedValSet p n \ finiteExpansionSet p)).toReal = s₀ := by
    rw [hdim_eq, ENNReal.toReal_ofReal hs₀0]
  dsimp only
  rw [hs_eq]
  refine ⟨hs₀_sum, hP0, fun t ht ↦ ?_, hs₀_pos⟩
  exact (strictAnti_bowen_sum p hn).injective (ht.trans hs₀_sum.symm)

/-- **Bowen's Hausdorff dimension formula**: for $1 \le n$ and any $\rho$ whose symbolic pullback
is $\theta$-Hölder ($0 < \theta < 1$), $\mathcal{T}(0) = \dim_{\mathrm{H}}(p\mathbb{Z}_{p,n}
\setminus F)$, $P_n(-\dim_{\mathrm{H}}(p\mathbb{Z}_{p,n} \setminus F) \log \psi) = 0$, and
$\dim_{\mathrm{H}}(p\mathbb{Z}_{p,n} \setminus F)$ is the unique real root $\tilde{s}$ of
$\sum_{k=1}^n p^{-k\tilde{s}} = 1/(p - 1)$ (strictly positive iff $2 \le n(p - 1)$). -/
theorem bowen_formula_boundedValSet {n : ℕ} (hn : 1 ≤ n) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {ρ : ↥((finiteExpansionSet p)ᶜ) → ℝ} (hρ : IsOneSidedHolder θ (boundedPullback p n ρ)) :
    let s := (dimH (boundedValSet p n \ finiteExpansionSet p)).toReal
    boundedTemp p n ρ 0 = s ∧
      boundedGeomPressure p n s = 0 ∧
      (∑ k ∈ Finset.Icc 1 n, (p : ℝ) ^ (-(k : ℝ) * s)) = 1 / ((p : ℝ) - 1) ∧
      (∀ t : ℝ, (∑ k ∈ Finset.Icc 1 n, (p : ℝ) ^ (-(k : ℝ) * t)) = 1 / ((p : ℝ) - 1) → t = s) ∧
      (0 < s ↔ 2 ≤ n * (p - 1)) := by
  have : Nonempty (BoundedSymbol p n) := nonempty_boundedSymbol p hn
  obtain ⟨hsum, hP0, huniq, hpos⟩ := dimH_boundedValSet_sdiff_spec p hn
  dsimp only
  refine ⟨?_, hP0, hsum, huniq, hpos⟩
  have hη : IsOneSidedHolder θ (boundedNormPotential p n ρ) := by
    rw [boundedNormPotential_def]
    exact hρ.sub (isOneSidedHolder_const hθ0 _)
  rw [boundedTemp_def, symbolicTemp_eq_iff hθ0 hθ1 (isOneSidedHolder_boundedLogPsi p n hθ0) hη
    (exists_pos_le_boundedLogPsi p n)]
  simpa [boundedGeomPressure_eq_sftTopologicalPressure] using hP0

/-- At $p = 2, n = 1$, $\dim_{\mathrm{H}}(p\mathbb{Z}_{2,1} \setminus F) = 0$. -/
theorem dimH_boundedValSet_two_one_eq_zero :
    dimH (boundedValSet 2 1 \ finiteExpansionSet 2) = 0 :=
  dimH_boundedValSet_two_one_sdiff

/-- At $p = 2, n = 1$, the Bowen equation $\sum_{k=1}^1 2^{-ks} = 1/(2 - 1)$ has no strictly
positive real solution $s > 0$. -/
theorem not_exists_pos_bowen_root_two_one :
    ¬ ∃ s : ℝ, 0 < s ∧
      (∑ k ∈ Finset.Icc (1 : ℕ) 1, (2 : ℝ) ^ (-(k : ℝ) * s)) = 1 / ((2 : ℝ) - 1) := by
  rintro ⟨s, hs, heq⟩
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, neg_one_mul] at heq
  have hlt : (2 : ℝ) ^ (-s) < (2 : ℝ) ^ (0 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt one_lt_two (neg_lt_zero.mpr hs)
  rw [Real.rpow_zero] at hlt
  linarith

end BowenFormula

end Papers.arxiv_2601_05915
