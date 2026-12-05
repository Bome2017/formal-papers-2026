module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Terence L. J. Harris, Pertti Mattila, "On
   the parabolic Hausdorff dimension of orthogonal projections", arXiv:2606.27191,
   https://arxiv.org/abs/2606.27191. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_27191.SubspaceDimension

import PaperLib.Analysis.TwoEndsFurstenberg.Frostman
import PaperLib.MeasureTheory.Geometric.FrostmanLemma
import PaperLib.MeasureTheory.Geometric.SymbolicFrostman
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Sequences
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Parabolic Frostman's Lemma and Riesz Energy Characterizations of Parabolic Dimension
Parabolic Borel Frostman's Lemma on $\mathbb{P}^n$ via anisotropic symbolic coding on
`PiNat.weightedSymMetricSpace`, Frostman-to-energy integrability, Euclidean and parabolic Riesz
energy dimension bounds, sublevel potential concentration, and the three-way supremum identities
for `parabolicDim` on Borel sets under standard Lean axioms.
## Source correspondence
- `main.tex` (`arXiv:2606.27191`): Section 2 (`\label{Preli}`,
  `lines 234–245`), `\eqref{upperdensity}`, `\eqref{k_s1}`, `\eqref{k_s2}`, and $I_{E, s}(\mu)$.
## Formalization Notes
None.
-/
public section
noncomputable section
namespace Papers.arxiv_2606_27191
open Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal NNReal InnerProductSpace

/-! ### 1. Compact-Support and Measure-Restriction Helpers -/
private lemma isSupportedFiniteMeasure_of_isCompact_compl_null {d : ℕ}
    {A K : Set (EuclideanSpace ℝ (Fin d))} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure μ] (hK : IsCompact K) (hKA : K ⊆ A) (hKc : μ Kᶜ = 0) (hKpos : 0 < μ K) :
    IsSupportedFiniteMeasure A μ := by
  have hsupp := Measure.support_subset_of_isClosed hK.isClosed (mem_ae_iff.mpr hKc)
  exact isSupportedFiniteMeasure_iff.mpr ⟨hK.of_isClosed_subset Measure.isClosed_support hsupp,
    hsupp.trans hKA, hKpos.trans_le (measure_mono hKA), measure_lt_top μ Set.univ⟩
private lemma isSupportedFiniteMeasure_restrict_of_isCompact {d : ℕ}
    {A K : Set (EuclideanSpace ℝ (Fin d))} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure μ] (hK : IsCompact K) (hKA : K ⊆ A) (hKpos : 0 < μ K) :
    IsSupportedFiniteMeasure A (μ.restrict K) :=
  isSupportedFiniteMeasure_of_isCompact_compl_null hK hKA
    (by rw [Measure.restrict_apply hK.isClosed.measurableSet.compl, compl_inter_self,
          measure_empty]) (by rwa [Measure.restrict_apply_self])
private lemma measure_support_pos_of_isSupportedFiniteMeasure {d : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin d))} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : IsSupportedFiniteMeasure A μ) : 0 < μ μ.support := by
  obtain ⟨hK, _, hApos, _⟩ := isSupportedFiniteMeasure_iff.mp hμ
  have heq : μ μ.support = μ Set.univ := by
    conv_rhs => rw [← measure_add_measure_compl hK.isClosed.measurableSet]
    rw [Measure.measure_compl_support, add_zero]
  exact hApos.trans_le ((measure_mono (subset_univ A)).trans_eq heq.symm)
private lemma isSupportedFiniteMeasure_smul {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsSupportedFiniteMeasure A μ) {c : ℝ≥0}
    (hc : 0 < c) : IsSupportedFiniteMeasure A (c • μ) := by
  obtain ⟨hK, hKA, _, hlt⟩ := isSupportedFiniteMeasure_iff.mp hμ
  have : IsFiniteMeasure μ := ⟨hlt⟩
  refine isSupportedFiniteMeasure_of_isCompact_compl_null hK hKA
    (by rw [smul_apply, Measure.measure_compl_support, smul_zero]) ?_
  rw [smul_apply, ENNReal.smul_def, smul_eq_mul]
  exact ENNReal.mul_pos (ENNReal.coe_ne_zero.mpr hc.ne')
    (measure_support_pos_of_isSupportedFiniteMeasure hμ).ne'
private lemma le_of_sq_le_sq_pf {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b :=
  (le_abs_self a).trans (abs_of_nonneg hb ▸ sq_le_sq.mp h)
/-! ### 2. Parabolic Borel Frostman's Lemma via Anisotropic Symbolic Coding -/
private abbrev ParabolicAlphabet (n : ℕ) := (Fin n → Fin 2) × Fin 4
private instance instNontrivialParabolicAlphabet (n : ℕ) : Nontrivial (ParabolicAlphabet n) :=
  ⟨(fun _ ↦ 0, 0), (fun _ ↦ 0, 1), fun h ↦ Fin.zero_ne_one (congrArg Prod.snd h)⟩
@[instance_reducible] private def parabolicSymMetric (n : ℕ) :
    MetricSpace (ℕ → ParabolicAlphabet n) :=
  PiNat.weightedSymMetricSpace (fun _ : ParabolicAlphabet n ↦ (1 / 2 : ℝ))
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
private def prefixNat (b : ℕ) : ℕ → (ℕ → Fin b) → ℕ
  | 0, _ => 0 | k + 1, d => b * prefixNat b k d + (d k).1
private lemma prefixNat_eq_iff {b : ℕ} (k : ℕ) (d d' : ℕ → Fin b) :
    prefixNat b k d = prefixNat b k d' ↔ ∀ j < k, d j = d' j := by
  induction k with
  | zero => simp [prefixNat]
  | succ k ih =>
    refine ⟨fun h j hj ↦ ?_, fun h ↦ by
      simp [prefixNat, ih.mpr fun j hj ↦ h j (Nat.lt_succ_of_lt hj), h k (Nat.lt_succ_self k)]⟩
    change b * prefixNat b k d + (d k).1 = b * prefixNat b k d' + (d' k).1 at h
    have hdiv : prefixNat b k d = prefixNat b k d' := by nlinarith [(d k).2, (d' k).2]
    exact (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (ih.mp hdiv j)
      (fun hjk ↦ hjk ▸ Fin.ext (by nlinarith [hdiv]))
private lemma prefixNat_add_lt {b : ℕ} (k m : ℕ) (d : ℕ → Fin b) :
    prefixNat b (k + m) d < b ^ m * (prefixNat b k d + 1) := by
  induction m with | zero => simp | succ m ih =>
    calc prefixNat b (k + (m + 1)) d < b * (prefixNat b (k + m) d + 1) := by
          change b * prefixNat b (k + m) d + (d (k + m)).1 < _; linarith [(d (k + m)).2]
      _ ≤ b ^ (m + 1) * (prefixNat b k d + 1) := by
          rw [pow_succ', mul_assoc]; exact Nat.mul_le_mul_left b ih
private lemma prefixNat_div_eq_sum {b : ℕ} (hb : 0 < b) (k : ℕ) (d : ℕ → Fin b) :
    ((prefixNat b k d : ℕ) : ℝ) / (b : ℝ) ^ k =
      ∑ j ∈ Finset.range k, ((d j : ℕ) : ℝ) / (b : ℝ) ^ (j + 1) := by
  induction k with | zero => simp [prefixNat] | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]; simp only [prefixNat, Nat.cast_add, Nat.cast_mul, pow_succ]
    field_simp [Nat.cast_ne_zero.mpr hb.ne']
private def baseExpansion (b : ℕ) (d : ℕ → Fin b) : ℝ := ∑' j, ((d j : ℕ) : ℝ) / (b : ℝ) ^ (j + 1)
private lemma baseExpansion_term_le {b : ℕ} (hb : 2 ≤ b) (d : ℕ → Fin b) (j : ℕ) :
    ((d j : ℕ) : ℝ) / (b : ℝ) ^ (j + 1) ≤ (1 / (b : ℝ)) ^ j := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  calc ((d j : ℕ) : ℝ) / (b : ℝ) ^ (j + 1) ≤ (b : ℝ) / ((b : ℝ) ^ j * (b : ℝ)) := by
        rw [pow_succ]; gcongr; exact Nat.cast_le.mpr (d j).2.le
    _ = (1 / (b : ℝ)) ^ j := by rw [one_div_pow]; field_simp [hb0.ne']
private lemma summable_baseExpansion {b : ℕ} (hb : 2 ≤ b) (d : ℕ → Fin b) :
    Summable (fun j : ℕ ↦ ((d j : ℕ) : ℝ) / (b : ℝ) ^ (j + 1)) := by
  have hb1 : (1 : ℝ) < b := by exact_mod_cast hb
  exact Summable.of_nonneg_of_le (fun _ ↦ by positivity) (baseExpansion_term_le hb d)
    (summable_geometric_of_lt_one (by positivity) ((div_lt_one (by positivity)).mpr hb1))
private lemma continuous_baseExpansion {b : ℕ} (hb : 2 ≤ b) : Continuous (baseExpansion b) := by
  have hb1 : (1 : ℝ) < b := by exact_mod_cast hb
  exact continuous_tsum (fun j ↦ ((continuous_of_discreteTopology :
      Continuous fun x : Fin b ↦ ((x : ℕ) : ℝ)).comp (continuous_apply j)).div_const _)
    (summable_geometric_of_lt_one (by positivity) ((div_lt_one (by positivity)).mpr hb1))
    fun j d ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact baseExpansion_term_le hb d j
private lemma baseExpansion_bounds {b : ℕ} (hb : 2 ≤ b) (k : ℕ) (d : ℕ → Fin b) :
    ((prefixNat b k d : ℕ) : ℝ) / (b : ℝ) ^ k ≤ baseExpansion b d ∧
      baseExpansion b d ≤ ((prefixNat b k d : ℕ) : ℝ) / (b : ℝ) ^ k + 1 / (b : ℝ) ^ k := by
  have hb_pos : 0 < b := Nat.zero_lt_of_lt hb; have hsum := summable_baseExpansion hb d
  refine ⟨prefixNat_div_eq_sum hb_pos k d ▸
    hsum.sum_le_tsum (Finset.range k) fun _ _ ↦ by positivity,
    hsum.tsum_le_of_sum_range_le fun N ↦ ?_⟩
  rcases le_or_gt N k with hNk | hkN
  · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hNk) fun _ _ _ ↦ by
      positivity).trans ((prefixNat_div_eq_sum hb_pos k d).symm.le.trans
        (le_add_of_nonneg_right (by positivity)))
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkN.le
    rw [← prefixNat_div_eq_sum hb_pos (k + m) d]
    have hlt : ((prefixNat b (k + m) d : ℕ) : ℝ) ≤ (b : ℝ) ^ m * ((prefixNat b k d : ℝ) + 1) := by
      exact_mod_cast (prefixNat_add_lt k m d).le
    calc ((prefixNat b (k + m) d : ℕ) : ℝ) / (b : ℝ) ^ (k + m)
        ≤ ((b : ℝ) ^ m * ((prefixNat b k d : ℝ) + 1)) / ((b : ℝ) ^ k * (b : ℝ) ^ m) := by
          rw [pow_add]; gcongr
      _ = ((prefixNat b k d : ℕ) : ℝ) / (b : ℝ) ^ k + 1 / (b : ℝ) ^ k := by
          field_simp [show (b : ℝ) ≠ 0 by positivity]
private lemma exists_baseExpansion_eq {b : ℕ} (hb : 2 ≤ b) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ∃ d : ℕ → Fin b, baseExpansion b d = u := by
  have hb_pos : 0 < b := Nat.zero_lt_of_lt hb; have hb1 : (1 : ℝ) < b := by exact_mod_cast hb
  have htend : Tendsto (fun k : ℕ ↦ (1 / (b : ℝ)) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one (by positivity)).mpr hb1)
  rcases eq_or_lt_of_le hu.2 with rfl | hu_lt1
  · let d : ℕ → Fin b := fun _ ↦ ⟨b - 1, by omega⟩
    have hpref : ∀ k : ℕ, prefixNat b k d + 1 = b ^ k := fun k ↦ by
      induction k with | zero => simp [prefixNat] | succ k ih =>
        calc prefixNat b (k + 1) d + 1 = b * prefixNat b k d + ((b - 1) + 1) := by
              dsimp [prefixNat, d]; ring
          _ = b ^ (k + 1) := by
              rw [Nat.sub_add_cancel (by omega : 1 ≤ b), ← mul_add_one, ih, pow_succ']
    refine ⟨d, le_antisymm (by simpa [prefixNat] using (baseExpansion_bounds hb 0 d).2)
      (le_of_forall_pos_le_add fun ε hε ↦ ?_)⟩
    obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds hε)).exists
    have hlo := (baseExpansion_bounds hb k d).1
    have hp : ((prefixNat b k d : ℕ) : ℝ) = (b : ℝ) ^ k - 1 := by
      have := congrArg (Nat.cast (R := ℝ)) (hpref k); push_cast at this; linarith
    rw [hp, sub_div, div_self (pow_ne_zero k (by positivity)), ← one_div_pow] at hlo; linarith
  · let d : ℕ → Fin b := fun k ↦ ⟨⌊u * (b : ℝ) ^ (k + 1)⌋₊ % b, Nat.mod_lt _ hb_pos⟩
    have hpref : ∀ k : ℕ, prefixNat b k d = ⌊u * (b : ℝ) ^ k⌋₊ := fun k ↦ by
      induction k with | zero => simp [prefixNat, Nat.floor_eq_zero.mpr hu_lt1] | succ k ih =>
        set x : ℝ := u * (b : ℝ) ^ k; have hx0 : 0 ≤ x := mul_nonneg hu.1 (by positivity)
        have hlo_n : ⌊x⌋₊ * b ≤ ⌊(b : ℝ) * x⌋₊ := Nat.le_floor <| by
          push_cast; linarith [mul_le_mul_of_nonneg_left (Nat.floor_le hx0)
            (show (0 : ℝ) ≤ b by positivity)]
        have hhi_n : ⌊(b : ℝ) * x⌋₊ < (⌊x⌋₊ + 1) * b :=
          (Nat.floor_lt (mul_nonneg (by positivity) hx0)).mpr <| by
            push_cast; linarith [mul_lt_mul_of_pos_left (Nat.lt_floor_add_one x)
              (show (0 : ℝ) < b by positivity)]
        have hdiv : ⌊u * (b : ℝ) ^ (k + 1)⌋₊ / b = ⌊x⌋₊ := by
          rw [show u * (b : ℝ) ^ (k + 1) = (b : ℝ) * x by dsimp [x]; ring]
          have := (Nat.le_div_iff_mul_le hb_pos).mpr hlo_n
          have := (Nat.div_lt_iff_lt_mul hb_pos).mpr hhi_n; omega
        calc prefixNat b (k + 1) d = b * ⌊x⌋₊ + ⌊u * (b : ℝ) ^ (k + 1)⌋₊ % b := by
              simp [prefixNat, ih, d, x]
          _ = ⌊u * (b : ℝ) ^ (k + 1)⌋₊ := by rw [← hdiv]; exact Nat.div_add_mod _ _
    refine ⟨d, sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto' htend fun k ↦ ?_))⟩
    obtain ⟨h1, h2⟩ := baseExpansion_bounds hb k d; rw [hpref k] at h1 h2
    have hbp : (0 : ℝ) < (b : ℝ) ^ k := by positivity
    have hu_lo := (div_le_iff₀ hbp).mpr (Nat.floor_le (mul_nonneg hu.1 hbp.le))
    have hu_hi : u ≤ ((⌊u * (b : ℝ) ^ k⌋₊ : ℕ) : ℝ) / (b : ℝ) ^ k + 1 / (b : ℝ) ^ k := by
      rw [← add_div, le_div_iff₀ hbp]; exact (Nat.lt_floor_add_one (u * (b : ℝ) ^ k)).le
    rw [one_div_pow, abs_sub_le_iff]; exact ⟨by linarith, by linarith⟩
private def parabolicCode {n : ℕ} (ω : ℕ → ParabolicAlphabet n) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  mkSpaceTime (WithLp.toLp 2 fun i : Fin n ↦ baseExpansion 2 (fun j ↦ (ω j).1 i))
    (baseExpansion 4 (fun j ↦ (ω j).2))
private lemma continuous_parabolicCode (n : ℕ) : Continuous (parabolicCode (n := n)) := by
  have hsp : Continuous fun ω : ℕ → ParabolicAlphabet n ↦
      WithLp.toLp 2 fun i : Fin n ↦ baseExpansion 2 (fun j ↦ (ω j).1 i) :=
    (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦
      (continuous_baseExpansion (by norm_num)).comp <| continuous_pi fun j ↦
        (continuous_apply i : Continuous fun f : Fin n → Fin 2 ↦ f i).comp (continuous_fst.comp
          (continuous_apply j : Continuous fun ω : ℕ → ParabolicAlphabet n ↦ ω j))
  have htm : Continuous fun ω : ℕ → ParabolicAlphabet n ↦ baseExpansion 4 (fun j ↦ (ω j).2) :=
    (continuous_baseExpansion (by norm_num)).comp <| continuous_pi fun j ↦
      continuous_snd.comp (continuous_apply j : Continuous fun ω : ℕ → ParabolicAlphabet n ↦ ω j)
  rw [show parabolicCode (n := n) = fun ω ↦
      spatialIncl (WithLp.toLp 2 fun i : Fin n ↦ baseExpansion 2 (fun j ↦ (ω j).1 i)) +
        (baseExpansion 4 (fun j ↦ (ω j).2)) • verticalUnit n from
      funext fun _ ↦ mkSpaceTime_def _ _]
  exact (spatialIncl.continuous.comp hsp).add (htm.smul continuous_const)
private lemma range_parabolicCode (n : ℕ) : Set.range (parabolicCode (n := n)) =
    {p : EuclideanSpace ℝ (Fin (n + 1)) | ∀ i : Fin (n + 1), p.ofLp i ∈ Set.Icc (0 : ℝ) 1} := by
  ext p; refine ⟨?_, fun hp ↦ ?_⟩
  · rintro ⟨ω, rfl⟩ i; refine Fin.lastCases ?_ (fun ℓ ↦ ?_) i
    · rw [← timePart_apply, parabolicCode, timePart_mkSpaceTime]
      simpa [prefixNat] using baseExpansion_bounds (b := 4) (by norm_num) 0 (fun j ↦ (ω j).2)
    · rw [← spatialPart_apply, parabolicCode, spatialPart_mkSpaceTime]
      simpa [prefixNat] using baseExpansion_bounds (b := 2) (by norm_num) 0 (fun j ↦ (ω j).1 ℓ)
  · have hex_sp : ∀ i : Fin n, ∃ d : ℕ → Fin 2, baseExpansion 2 d = p.ofLp (Fin.castSucc i) :=
      fun i ↦ exists_baseExpansion_eq (by norm_num) (hp (Fin.castSucc i))
    obtain ⟨dt, hdt⟩ := exists_baseExpansion_eq (b := 4) (by norm_num) (hp (Fin.last n))
    refine ⟨fun j ↦ (fun i ↦ (hex_sp i).choose j, dt j), ?_⟩
    conv_rhs => rw [← mkSpaceTime_spatialPart_timePart p]
    unfold parabolicCode; congr 1
    · ext i; simpa using (hex_sp i).choose_spec
    · simpa [timePart_apply] using hdt
private lemma lipschitz_toParabolic_comp_parabolicCode (n : ℕ) :
    @LipschitzWith (ℕ → ParabolicAlphabet n) (ParabolicSpace n)
      (parabolicSymMetric n).toEMetricSpace.toPseudoEMetricSpace _
      ⟨√((n : ℝ) + 1), Real.sqrt_nonneg _⟩ (toParabolic n ∘ parabolicCode) := by
  let _ : MetricSpace (ℕ → ParabolicAlphabet n) := parabolicSymMetric n
  refine LipschitzWith.of_dist_le_mul fun ω ω' ↦ ?_
  rcases eq_or_ne ω ω' with rfl | hne; · simp
  change dist (toParabolic n (parabolicCode ω)) (toParabolic n (parabolicCode ω')) ≤
    √((n : ℝ) + 1) * dist ω ω'
  rw [dist_toParabolic]; set k : ℕ := PiNat.firstDiff ω ω'
  have hdist : dist ω ω' = (1 / 2 : ℝ) ^ k := by
    change @dist _ (parabolicSymMetric n).toDist ω ω' = _
    rw [parabolicSymMetric, PiNat.weightedSymMetricSpace_dist_eq,
      PiNat.weightedSymDist_of_ne _ hne, Finset.prod_const, Finset.card_range]
  have hagree : ∀ j < k, ω j = ω' j := fun _ hj ↦ PiNat.apply_eq_of_lt_firstDiff hj
  rw [hdist]; refine le_of_sq_le_sq_pf (by positivity) ?_
  rw [parabolicNorm_sq, mul_pow, Real.sq_sqrt (by positivity)]
  have hsp : ‖spatialPart (parabolicCode ω - parabolicCode ω')‖ ^ 2 ≤
      (n : ℝ) * ((1 / 2 : ℝ) ^ k) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    refine (Finset.sum_le_sum (g := fun _ : Fin n ↦ ((1 / 2 : ℝ) ^ k) ^ 2) fun i _ ↦ ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul])
    rw [Real.norm_eq_abs]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    have hpref : prefixNat 2 k (fun j ↦ (ω j).1 i) = prefixNat 2 k (fun j ↦ (ω' j).1 i) :=
      (prefixNat_eq_iff k _ _).mpr fun j hj ↦ by simp [hagree j hj]
    obtain ⟨h1, h2⟩ := baseExpansion_bounds (b := 2) (by norm_num) k (fun j ↦ (ω j).1 i)
    obtain ⟨h3, h4⟩ := baseExpansion_bounds (b := 2) (by norm_num) k (fun j ↦ (ω' j).1 i)
    rw [← hpref] at h3 h4
    rw [show (spatialPart (parabolicCode ω - parabolicCode ω')).ofLp i =
        baseExpansion 2 (fun j ↦ (ω j).1 i) - baseExpansion 2 (fun j ↦ (ω' j).1 i) by
      simp [parabolicCode], one_div_pow, abs_sub_le_iff]; exact ⟨by linarith, by linarith⟩
  have htm : |timePart (parabolicCode ω - parabolicCode ω')| ≤ ((1 / 2 : ℝ) ^ k) ^ 2 := by
    have hpref : prefixNat 4 k (fun j ↦ (ω j).2) = prefixNat 4 k (fun j ↦ (ω' j).2) :=
      (prefixNat_eq_iff k _ _).mpr fun j hj ↦ by simp [hagree j hj]
    obtain ⟨h1, h2⟩ := baseExpansion_bounds (b := 4) (by norm_num) k (fun j ↦ (ω j).2)
    obtain ⟨h3, h4⟩ := baseExpansion_bounds (b := 4) (by norm_num) k (fun j ↦ (ω' j).2)
    rw [← hpref] at h3 h4
    have h4eq : (1 : ℝ) / ((4 : ℕ) : ℝ) ^ k = ((1 / 2 : ℝ) ^ k) ^ 2 := by
      calc (1 : ℝ) / ((4 : ℕ) : ℝ) ^ k = ((1 / 2 : ℝ) ^ 2) ^ k := by norm_num [one_div_pow]
        _ = ((1 / 2 : ℝ) ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
    rw [show timePart (parabolicCode ω - parabolicCode ω') =
        baseExpansion 4 (fun j ↦ (ω j).2) - baseExpansion 4 (fun j ↦ (ω' j).2) by
      simp [parabolicCode], abs_sub_le_iff]; exact ⟨by linarith, by linarith⟩
  linarith
private lemma exists_dyadic_shell_lt_one {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) :
    ∃ k : ℕ, (1 / 2 : ℝ) ^ (k + 1) ≤ d ∧ d < (1 / 2 : ℝ) ^ k := by
  classical
  have hex : ∃ m : ℕ, (1 / 2 : ℝ) ^ (m + 1) ≤ d :=
    (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)).eventually (gt_mem_nhds hd0)).exists.imp fun _ hm ↦ hm.le
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases hk : Nat.find hex with _ | k'
  · simpa using hd1
  · exact not_le.mp (@Nat.find_min _ _ hex k' (by omega))
private lemma int_mem_Icc_floor_of_prefix_bound {P : ℕ} {b : ℝ} (hb : 0 < b) {y p : ℝ}
    (hPy_lo : (P : ℝ) / b ≤ y) (hPy_hi : y ≤ (P : ℝ) / b + 1 / b) (hyp : |y - p| < 1 / b) :
    (P : ℤ) ∈ Finset.Icc (⌊b * p⌋ - 1) (⌊b * p⌋ + 1) := by
  have h1 : (P : ℝ) ≤ b * y := mul_comm y b ▸ (div_le_iff₀ hb).mp hPy_lo
  have h2 : b * y ≤ (P : ℝ) + 1 :=
    (mul_le_mul_of_nonneg_left hPy_hi hb.le).trans_eq (by field_simp [hb.ne'])
  have h3 : b * p - 1 < b * y := by
    linarith [mul_lt_mul_of_pos_left (abs_lt.mp hyp).1 hb,
      show b * (-(1 / b)) = -1 by field_simp [hb.ne']]
  have h4 : b * y < b * p + 1 := by
    linarith [mul_lt_mul_of_pos_left (abs_lt.mp hyp).2 hb,
      show b * (1 / b) = 1 by field_simp [hb.ne']]
  have hlo : ⌊b * p⌋ - 1 < (P : ℤ) + 1 := by
    exact_mod_cast (show ((⌊b * p⌋ - 1 : ℤ) : ℝ) < (P : ℝ) + 1 by
      push_cast; linarith [Int.floor_le (b * p)])
  have hhi : (P : ℤ) < ⌊b * p⌋ + 2 := by
    exact_mod_cast (show (P : ℝ) < ((⌊b * p⌋ + 2 : ℤ) : ℝ) by
      push_cast; linarith [Int.lt_floor_add_one (b * p)])
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
private lemma parabolicGrowth_map_parabolicCode_lt_top {n : ℕ} {s : ℝ} (hs : 0 < s)
    {μ₀ : Measure (ℕ → ParabolicAlphabet n)} [IsFiniteMeasure μ₀]
    (hcyl : ∀ w : List (ParabolicAlphabet n), μ₀ (PiNat.wordCylinder w) ≤
      ENNReal.ofReal (PiNat.wordWeight (fun _ ↦ (1 / 2 : ℝ)) w ^ s)) :
    parabolicGrowth s (μ₀.map parabolicCode) < ⊤ := by
  classical
  set C₁ : ℝ≥0∞ := ((3 : ℝ≥0∞) ^ (n + 1)) * ENNReal.ofReal ((2 : ℝ) ^ s)
  set C : ℝ≥0∞ := max C₁ (μ₀ Set.univ)
  refine lt_of_le_of_lt ?_ (max_lt
    (ENNReal.mul_lt_top (ENNReal.pow_lt_top (by norm_num)) ENNReal.ofReal_lt_top)
    (measure_lt_top μ₀ Set.univ) : C < ⊤)
  rw [parabolicGrowth_def]; refine iSup_le fun p ↦ iSup_le ?_; rintro ⟨r, hr0⟩; dsimp only
  refine (ENNReal.div_le_iff_le_mul
    (Or.inl (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr0 s)).ne')
    (Or.inl ENNReal.ofReal_ne_top)).mpr ?_
  rw [Measure.map_apply (continuous_parabolicCode n).measurable (measurableSet_parabolicBall p r)]
  rcases lt_or_ge r 1 with hr_lt1 | hr1
  · obtain ⟨k, hk_le, hr_lt_k⟩ := exists_dyadic_shell_lt_one hr0 hr_lt1
    let wordCode : (Fin k → ParabolicAlphabet n) → (Fin n → ℤ) × ℤ := fun g ↦
      (fun i ↦ (prefixNat 2 k (fun j ↦ if hj : j < k then (g ⟨j, hj⟩).1 i else 0) : ℤ),
       (prefixNat 4 k (fun j ↦ if hj : j < k then (g ⟨j, hj⟩).2 else 0) : ℤ))
    have hwordCode_inj : Function.Injective wordCode := fun g g' hgg' ↦ by
      ext ⟨j, hj⟩ : 1; refine Prod.ext (funext fun i ↦ ?_) ?_
      · simpa [hj] using (prefixNat_eq_iff k _ _).mp
          (Int.ofNat.inj (congrFun (congrArg Prod.fst hgg') i)) j hj
      · simpa [hj] using (prefixNat_eq_iff k _ _).mp
          (Int.ofNat.inj (congrArg Prod.snd hgg')) j hj
    let boxSp : Finset (Fin n → ℤ) := Fintype.piFinset fun i : Fin n ↦
      Finset.Icc (⌊(2 : ℝ) ^ k * p.ofLp (Fin.castSucc i)⌋ - 1)
        (⌊(2 : ℝ) ^ k * p.ofLp (Fin.castSucc i)⌋ + 1)
    let boxTm : Finset ℤ := Finset.Icc (⌊(4 : ℝ) ^ k * p.ofLp (Fin.last n)⌋ - 1)
      (⌊(4 : ℝ) ^ k * p.ofLp (Fin.last n)⌋ + 1)
    let S : Finset (Fin k → ParabolicAlphabet n) :=
      Finset.univ.filter fun g ↦ wordCode g ∈ boxSp ×ˢ boxTm
    have hS_card : S.card ≤ 3 ^ (n + 1) := by
      have hcard_Icc : ∀ m : ℤ, (Finset.Icc (m - 1) (m + 1)).card = 3 := fun m ↦ by
        rw [Int.card_Icc]; omega
      have hbox : (boxSp ×ˢ boxTm).card = 3 ^ (n + 1) := by
        dsimp only [boxSp, boxTm]; rw [Finset.card_product, Fintype.card_piFinset]
        simp_rw [hcard_Icc, Finset.prod_const, Finset.card_fin, pow_succ]
      exact hbox ▸ Finset.card_le_card_of_injOn wordCode
        (fun g hg ↦ (Finset.mem_filter.mp hg).2) (fun _ _ _ _ h ↦ hwordCode_inj h)
    have hcov : parabolicCode ⁻¹' parabolicBall p r ⊆
        ⋃ g ∈ S, PiNat.wordCylinder (List.ofFn g) := fun ω hω ↦ by
      rw [mem_preimage, mem_parabolicBall_iff] at hω
      let g : Fin k → ParabolicAlphabet n := fun j ↦ ω j.1
      refine mem_iUnion₂.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ g,
        Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_, ?_⟩⟩,
        PiNat.mem_wordCylinder_iff.mpr fun j hj ↦ by simp [g]⟩
      · dsimp only [wordCode]
        have hp2 : prefixNat 2 k (fun j ↦ if hj : j < k then (g ⟨j, hj⟩).1 i else 0) =
            prefixNat 2 k (fun j ↦ (ω j).1 i) :=
          (prefixNat_eq_iff k _ _).mpr fun j hj ↦ by simp [g, hj]
        rw [hp2]; obtain ⟨hlo, hhi⟩ := baseExpansion_bounds (by norm_num) k (fun j ↦ (ω j).1 i)
        refine int_mem_Icc_floor_of_prefix_bound (by positivity) hlo hhi ?_
        rw [show |baseExpansion 2 (fun j ↦ (ω j).1 i) - p.ofLp (Fin.castSucc i)| =
            ‖(spatialPart (parabolicCode ω - p)).ofLp i‖ by
          rw [Real.norm_eq_abs, map_sub]; simp [parabolicCode, spatialPart_apply], ← one_div_pow]
        exact (PiLp.norm_apply_le _ i).trans_lt
          ((norm_spatialPart_le_parabolicNorm _).trans_lt (hω.trans hr_lt_k))
      · dsimp only [wordCode, boxTm]
        have hp4 : prefixNat 4 k (fun j ↦ if hj : j < k then (g ⟨j, hj⟩).2 else 0) =
            prefixNat 4 k (fun j ↦ (ω j).2) :=
          (prefixNat_eq_iff k _ _).mpr fun j hj ↦ by simp [g, hj]
        rw [hp4]; obtain ⟨hlo, hhi⟩ := baseExpansion_bounds (by norm_num) k (fun j ↦ (ω j).2)
        refine int_mem_Icc_floor_of_prefix_bound (by positivity) hlo hhi ?_
        rw [show |baseExpansion 4 (fun j ↦ (ω j).2) - p.ofLp (Fin.last n)| =
            |timePart (parabolicCode ω - p)| by
          rw [map_sub, parabolicCode, timePart_mkSpaceTime, timePart_apply]]
        refine ((abs_timePart_le_parabolicNorm_sq (parabolicCode ω - p)).trans_lt
          (pow_lt_pow_left₀ (hω.trans hr_lt_k) (parabolicNorm_nonneg _) two_ne_zero)).trans_eq ?_
        calc ((1 / 2 : ℝ) ^ k) ^ 2 = ((1 / 2 : ℝ) ^ 2) ^ k := by rw [← pow_mul, mul_comm, pow_mul]
          _ = 1 / ((4 : ℕ) : ℝ) ^ k := by norm_num [one_div_pow]
    have h2r : (1 / 2 : ℝ) ^ k ≤ 2 * r := by
      linarith [show (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ k / 2 by ring]
    calc μ₀ (parabolicCode ⁻¹' parabolicBall p r)
        ≤ ∑ _ ∈ S, ENNReal.ofReal (((1 / 2 : ℝ) ^ k) ^ s) :=
          ((measure_mono hcov).trans (measure_biUnion_finset_le S _)).trans
            (Finset.sum_le_sum fun g _ ↦ by
              simpa [PiNat.wordWeight_const, List.length_ofFn] using hcyl (List.ofFn g))
      _ ≤ ((3 : ℝ≥0∞) ^ (n + 1)) * ENNReal.ofReal ((2 * r) ^ s) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul' (by exact_mod_cast hS_card)
            (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) h2r hs.le))
      _ = C₁ * ENNReal.ofReal (r ^ s) := by
          rw [Real.mul_rpow zero_le_two hr0.le, ENNReal.ofReal_mul (by positivity), ← mul_assoc]
      _ ≤ C * ENNReal.ofReal (r ^ s) := mul_le_mul' (le_max_left _ _) le_rfl
  · calc μ₀ (parabolicCode ⁻¹' parabolicBall p r)
        ≤ μ₀ Set.univ * 1 := by rw [mul_one]; exact measure_mono (subset_univ _)
      _ ≤ C * ENNReal.ofReal (r ^ s) := mul_le_mul' (le_max_right _ _)
          (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (Real.one_le_rpow hr1 hs.le))
/-- Parabolic Borel Frostman's Lemma: for any Borel set $A \subseteq \mathbb{P}^n$ and
$0 < s < \dim A$, there exists $\mu \in \mathcal{M}(A)$ with `parabolicGrowth s μ < ⊤`. -/
theorem exists_isSupportedFiniteMeasure_parabolicGrowth_lt_top {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hA : MeasurableSet A) {s : ℝ} (hs : 0 < s)
    (hlt : ENNReal.ofReal s < parabolicDim A) :
    ∃ μ, IsSupportedFiniteMeasure A μ ∧ parabolicGrowth s μ < ⊤ := by
  let unitCube : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    {p | ∀ i : Fin (n + 1), p.ofLp i ∈ Set.Icc (0 : ℝ) 1}
  have hcube_meas : MeasurableSet unitCube := by
    rw [show unitCube = ⋂ i : Fin (n + 1),
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ) ⁻¹' Set.Icc 0 1 by
      ext p; simp [unitCube]]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_Icc.preimage (EuclideanSpace.proj i).continuous.measurable
  let vecZ : (Fin (n + 1) → ℤ) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun z ↦ WithLp.toLp 2 fun i ↦ (z i : ℝ)
  have hcov_univ : A = ⋃ z : Fin (n + 1) → ℤ, (A ∩ ((· + vecZ z) '' unitCube)) := by
    ext p; simp only [mem_iUnion, mem_inter_iff]
    exact ⟨fun hpA ↦ ⟨fun i ↦ ⌊p.ofLp i⌋, hpA, p - vecZ fun i ↦ ⌊p.ofLp i⌋, fun i ↦
      ⟨sub_nonneg.mpr (Int.floor_le (p.ofLp i)),
        sub_le_iff_le_add'.mpr (Int.lt_floor_add_one (p.ofLp i)).le⟩,
      sub_add_cancel p _⟩, fun ⟨_, hpA, _⟩ ↦ hpA⟩
  rw [hcov_univ, parabolicDim_iUnion] at hlt; obtain ⟨z, hz⟩ := lt_iSup_iff.mp hlt
  let v := vecZ z; let A₀ : Set (EuclideanSpace ℝ (Fin (n + 1))) := ((· + v) ⁻¹' A) ∩ unitCube
  have hA₀_img : (· + v) '' A₀ = A ∩ ((· + v) '' unitCube) := by
    ext p; simp only [A₀, mem_image, mem_inter_iff, mem_preimage]
    exact ⟨fun ⟨q, ⟨hqA, hqC⟩, hqp⟩ ↦ ⟨hqp ▸ hqA, q, hqC, hqp⟩,
      fun ⟨hpA, q, hqC, hqp⟩ ↦ ⟨q, ⟨hqp.symm ▸ hpA, hqC⟩, hqp⟩⟩
  have hA₀_dim : ENNReal.ofReal s < parabolicDim A₀ := by
    rwa [← parabolicDim_image_add_right v A₀, hA₀_img]
  let E : Set (ℕ → ParabolicAlphabet n) := parabolicCode ⁻¹' A₀
  have hE_meas : MeasurableSet E := ((hA.preimage (measurable_add_const v)).inter
    hcube_meas).preimage (continuous_parabolicCode n).measurable
  have hE_img : parabolicCode '' E = A₀ :=
    image_preimage_eq_of_subset (inter_subset_right.trans_eq (range_parabolicCode n).symm)
  have hE_dim : ENNReal.ofReal s <
      @dimH (ℕ → ParabolicAlphabet n) (parabolicSymMetric n).toEMetricSpace E := by
    refine hA₀_dim.trans_le ?_; rw [parabolicDim_def, ← hE_img, ← image_comp]
    let _ : MetricSpace (ℕ → ParabolicAlphabet n) := parabolicSymMetric n
    exact (lipschitz_toParabolic_comp_parabolicCode n).dimH_image_le E
  obtain ⟨μ₀, hfin₀, _, hμ₀_pos, hμ₀_cyl, _, _⟩ :=
    MeasureTheory.exists_frostman_measure_weightedSym
      (r := fun _ : ParabolicAlphabet n ↦ (1 / 2 : ℝ))
      (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) hE_meas hs hE_dim
  let μ₁ : Measure (EuclideanSpace ℝ (Fin (n + 1))) := μ₀.map (fun ω ↦ parabolicCode ω + v)
  have hμ₁_A_pos : 0 < μ₁ A :=
    (Measure.map_apply ((continuous_parabolicCode n).add continuous_const).measurable hA).symm ▸
      hμ₀_pos.trans_le (measure_mono fun _ hω ↦ hω.1)
  have hμ₁_growth : parabolicGrowth s μ₁ < ⊤ := by
    refine lt_of_le_of_lt ?_ (parabolicGrowth_map_parabolicCode_lt_top hs hμ₀_cyl)
    rw [show μ₁ = (μ₀.map parabolicCode).map (· + v) from
      (Measure.map_map (measurable_add_const v) (continuous_parabolicCode n).measurable).symm,
      parabolicGrowth_def]; refine iSup_le fun p ↦ iSup_le ?_; rintro ⟨r, hr0⟩; dsimp only
    rw [Measure.map_apply (measurable_add_const v) (measurableSet_parabolicBall p r),
      show (· + v) ⁻¹' parabolicBall p r = parabolicBall (p - v) r by
        ext q; simp [parabolicBall_def, sub_eq_add_neg, add_assoc], parabolicGrowth_def]
    exact le_iSup₂ (f := fun q (t : {t : ℝ // 0 < t}) ↦
      (μ₀.map parabolicCode) (parabolicBall q t.1) / ENNReal.ofReal (t.1 ^ s)) (p - v) ⟨r, hr0⟩
  obtain ⟨K, hKA, hK_comp, hK_pos⟩ := hA.exists_lt_isCompact hμ₁_A_pos
  refine ⟨μ₁.restrict K, isSupportedFiniteMeasure_restrict_of_isCompact hK_comp hKA hK_pos,
    lt_of_le_of_lt ?_ hμ₁_growth⟩
  rw [parabolicGrowth_def, parabolicGrowth_def]
  exact iSup₂_mono fun p r ↦ ENNReal.div_le_div_right (Measure.restrict_apply_le K _) _
/-- Normalized Parabolic Borel Frostman's Lemma: for any Borel set $A \subseteq \mathbb{P}^n$ and
$0 < s < \dim A$, there exists $\mu \in \mathcal{M}(A)$ with `parabolicGrowth s μ ≤ 1`. -/
theorem exists_isSupportedFiniteMeasure_parabolicGrowth_le_one {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hA : MeasurableSet A) {s : ℝ} (hs : 0 < s)
    (hlt : ENNReal.ofReal s < parabolicDim A) :
    ∃ μ, IsSupportedFiniteMeasure A μ ∧ parabolicGrowth s μ ≤ 1 := by
  obtain ⟨μ₀, hμ₀, hgrowth⟩ := exists_isSupportedFiniteMeasure_parabolicGrowth_lt_top hA hs hlt
  let M : ℝ≥0 := (parabolicGrowth s μ₀).toNNReal + 1; have hM_pos : 0 < M := by positivity
  refine ⟨(M⁻¹ : ℝ≥0) • μ₀, isSupportedFiniteMeasure_smul hμ₀ (inv_pos.mpr hM_pos), ?_⟩
  rw [parabolicGrowth_def]; refine iSup_le fun p ↦ iSup_le ?_; rintro ⟨r, hr0⟩; dsimp only
  refine (ENNReal.div_le_iff_le_mul
    (Or.inl (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr0 s)).ne')
    (Or.inl ENNReal.ofReal_ne_top)).mpr ?_
  rw [one_mul, smul_apply, ENNReal.smul_def, smul_eq_mul]
  have hle_M : parabolicGrowth s μ₀ ≤ (M : ℝ≥0∞) := by
    dsimp only [M]; push_cast; rw [ENNReal.coe_toNNReal hgrowth.ne]; exact le_self_add
  refine (mul_le_mul_right ((measure_parabolicBall_le_parabolicGrowth μ₀ p hr0).trans
    (mul_le_mul_left hle_M _)) _).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.coe_mul, inv_mul_cancel₀ hM_pos.ne']; simp
/-! ### 3. Frostman–Energy Equivalences and Sublevel Concentration -/
private lemma lintegral_edist_rpow_lt_top_of_ball_le {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ] {α s : ℝ} {C : ℝ≥0∞}
    (hC : C < ⊤) (hs : 0 < s) (hsα : s < α)
    (hball : ∀ x : X, ∀ r : ℝ, 0 < r → μ (Metric.ball x r) ≤ C * ENNReal.ofReal (r ^ α)) :
    (∫⁻ x, ∫⁻ y, edist x y ^ (-s) ∂μ ∂μ) < ⊤ := by
  have hα : 0 < α := hs.trans hsα; have h12_eq : (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
  have hsing : ∀ x : X, μ {x} = 0 := fun x ↦ nonpos_iff_eq_zero.mp <| by
    have h0 : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (((1 / 2 : ℝ) ^ m) ^ α)) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]; refine (ENNReal.continuous_ofReal.tendsto 0).comp ?_
      rw [← Real.zero_rpow hα.ne']; exact ((Real.continuous_rpow_const hα.le).tendsto 0).comp
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    exact ge_of_tendsto' (by simpa using ENNReal.Tendsto.const_mul h0 (Or.inr hC.ne)) fun m ↦
      (measure_mono (singleton_subset_iff.mpr (Metric.mem_ball_self (by positivity)))).trans
        (hball x ((1 / 2 : ℝ) ^ m) (by positivity))
  set q : ℝ≥0∞ := ENNReal.ofReal ((1 / 2 : ℝ) ^ (α - s))
  have hq_lt1 : q < 1 := ENNReal.ofReal_one ▸ (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
    (Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr hsα))
  have hS_lt_top : (∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((k + 1 : ℕ) * s)) *
      ENNReal.ofReal (((1 / 2 : ℝ) ^ k) ^ α)) < ⊤ := by
    have hterm : ∀ k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((k + 1 : ℕ) * s)) *
        ENNReal.ofReal (((1 / 2 : ℝ) ^ k) ^ α) =
          ENNReal.ofReal ((2 : ℝ) ^ s) * q ^ k := fun k ↦ by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]; congr 1
      have h1 : ((1 / 2 : ℝ) ^ k) ^ α = (2 : ℝ) ^ (-(k : ℝ) * α) := by
        rw [h12_eq, ← Real.rpow_natCast ((2 : ℝ) ^ (-1 : ℝ)), ← Real.rpow_mul zero_le_two,
          ← Real.rpow_mul zero_le_two]; congr 1; ring
      have h2 : ((1 / 2 : ℝ) ^ (α - s)) ^ k = (2 : ℝ) ^ (-(k : ℝ) * (α - s)) := by
        rw [h12_eq, ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast,
          ← Real.rpow_mul zero_le_two]; congr 1; ring
      rw [h1, h2, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; congr 1; push_cast; ring
    simp_rw [hterm, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr hq_lt1))
  set B : ℝ≥0∞ := μ Set.univ + C * ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((k + 1 : ℕ) * s)) *
    ENNReal.ofReal (((1 / 2 : ℝ) ^ k) ^ α)
  have hinner : ∀ x : X, (∫⁻ y, edist x y ^ (-s) ∂μ) ≤ B := fun x ↦ by
    let g : ℕ → X → ℝ≥0∞ := fun k ↦ (Metric.ball x ((1 / 2 : ℝ) ^ k)).indicator
      (fun _ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((k + 1 : ℕ) * s)))
    have hx_ae : ∀ᵐ y ∂μ, y ≠ x := by rw [ae_iff]; simpa [Classical.not_not] using hsing x
    have hae : ∀ᵐ y ∂μ, edist x y ^ (-s) ≤ 1 + ∑' k : ℕ, g k y := by
      filter_upwards [hx_ae] with y hyx
      rw [edist_dist, dist_comm]; rcases le_or_gt 1 (dist y x) with hd1 | hd_lt1
      · exact ((ENNReal.rpow_le_rpow_of_nonpos
          (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hd1)
          (neg_nonpos.mpr hs.le)).trans_eq (ENNReal.one_rpow (-s))).trans le_self_add
      · obtain ⟨k, hk_lo, hk_hi⟩ := exists_dyadic_shell_lt_one (dist_pos.mpr hyx) hd_lt1
        refine (?_ : ENNReal.ofReal (dist y x) ^ (-s) ≤ g k y).trans
          (le_add_of_le_right (le_tsum (fun m ↦ g m y) k))
        dsimp only [g]; rw [Set.indicator_of_mem (Metric.mem_ball.mpr hk_hi)]
        refine (ENNReal.rpow_le_rpow_of_nonpos (ENNReal.ofReal_le_ofReal hk_lo)
          (neg_nonpos.mpr hs.le)).trans_eq ?_
        rw [ENNReal.ofReal_rpow_of_pos (by positivity)]; congr 1
        rw [h12_eq, ← Real.rpow_natCast ((2 : ℝ) ^ (-1 : ℝ)), ← Real.rpow_mul zero_le_two,
          ← Real.rpow_mul zero_le_two]; congr 1; push_cast; ring
    calc (∫⁻ y, edist x y ^ (-s) ∂μ) ≤ ∫⁻ y, (1 + ∑' k : ℕ, g k y) ∂μ := lintegral_mono_ae hae
      _ = μ Set.univ + ∑' k : ℕ, ∫⁻ y, g k y ∂μ := by
          rw [lintegral_add_left measurable_const, lintegral_one, lintegral_tsum
            fun _ ↦ (measurable_const.indicator isOpen_ball.measurableSet).aemeasurable]
      _ ≤ B := by
          dsimp only [B]; rw [← ENNReal.tsum_mul_left]; gcongr with k
          rw [lintegral_indicator isOpen_ball.measurableSet, lintegral_const,
            Measure.restrict_apply_univ]
          exact (mul_le_mul_right (hball x _ (by positivity)) _).trans_eq (by ring)
  exact (lintegral_mono hinner).trans_lt ((lintegral_const B).trans_lt
    (ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr ⟨measure_lt_top μ Set.univ,
      ENNReal.mul_lt_top hC hS_lt_top⟩) (measure_lt_top μ Set.univ)))
private lemma parabolicEnergy_eq_lintegral_map {n : ℕ} (s : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))) [IsFiniteMeasure μ] :
    parabolicEnergy s μ =
      ∫⁻ x, ∫⁻ y, edist x y ^ (-s) ∂(μ.map (toParabolic n)) ∂(μ.map (toParabolic n)) := by
  have hmeas_pair : Measurable (fun z : ParabolicSpace n × ParabolicSpace n ↦
      edist z.1 z.2 ^ (-s)) := (ENNReal.continuous_rpow_const.comp continuous_edist).measurable
  have h1 : ∀ x : ParabolicSpace n,
      (∫⁻ y, edist x y ^ (-s) ∂(μ.map (toParabolic n))) =
        ∫⁻ q, edist x (toParabolic n q) ^ (-s) ∂μ := fun x ↦
    lintegral_map (hmeas_pair.comp (measurable_const.prodMk measurable_id))
      (toParabolic n).continuous.measurable
  have h2 : Measurable (fun x : ParabolicSpace n ↦
      ∫⁻ q, edist x (toParabolic n q) ^ (-s) ∂μ) :=
    Measurable.lintegral_prod_right' (hmeas_pair.comp
      (measurable_fst.prodMk ((toParabolic n).continuous.measurable.comp measurable_snd)))
  simp_rw [h1, lintegral_map h2 (toParabolic n).continuous.measurable,
    parabolicEnergy_def, parabolicKernel_sub_eq_edist]
/-- Every $\mu \in \mathcal{M}(A)$ with `parabolicGrowth α μ < ⊤` has `parabolicEnergy s μ < ⊤`
for all $0 < s < \alpha$. -/
theorem parabolicEnergy_lt_top_of_parabolicGrowth_lt_top {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin (n + 1)))} {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    (hμ : IsSupportedFiniteMeasure A μ) {α s : ℝ} (hgrowth : parabolicGrowth α μ < ⊤)
    (hs : 0 < s) (hsα : s < α) : parabolicEnergy s μ < ⊤ := by
  have _ : IsFiniteMeasure μ := ⟨(isSupportedFiniteMeasure_iff.mp hμ).2.2.2⟩
  rw [parabolicEnergy_eq_lintegral_map]
  refine lintegral_edist_rpow_lt_top_of_ball_le hgrowth hs hsα fun x r hr0 ↦ ?_
  rw [Measure.map_apply (toParabolic n).continuous.measurable isOpen_ball.measurableSet,
    show (toParabolic n) ⁻¹' Metric.ball x r = parabolicBall x.toEuclid r by
      rw [← preimage_toParabolic_ball, ← toParabolic_symm_apply,
        (toParabolic n).apply_symm_apply]]
  exact measure_parabolicBall_le_parabolicGrowth μ x.toEuclid hr0
/-- Finite parabolic $s$-energy on $\mu \in \mathcal{M}(A)$ gives `ofReal s ≤ parabolicDim A`. -/
theorem le_parabolicDim_of_parabolicEnergy_lt_top {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin (n + 1)))} {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    (hμ : IsSupportedFiniteMeasure A μ) {s : ℝ} (hs : 0 ≤ s) (hE : parabolicEnergy s μ < ⊤) :
    ENNReal.ofReal s ≤ parabolicDim A := by
  obtain ⟨hK_comp, hKA, _, hμ_univ⟩ := isSupportedFiniteMeasure_iff.mp hμ
  have _ : IsFiniteMeasure μ := ⟨hμ_univ⟩
  let ν := μ.map (toParabolic n); let F := toParabolic n '' μ.support
  have hF_meas := (hK_comp.image (toParabolic n).continuous).isClosed.measurableSet
  have hν_F : ν F = μ μ.support := by
    rw [Measure.map_apply (toParabolic n).continuous.measurable hF_meas,
      (toParabolic n).injective.preimage_image]
  have hI : (∫⁻ x in F, ∫⁻ y in F, edist x y ^ (-s) ∂ν ∂ν) < ⊤ :=
    ((lintegral_mono fun x ↦ lintegral_mono' Measure.restrict_le_self le_rfl).trans
      (lintegral_mono' Measure.restrict_le_self le_rfl)).trans_lt
      (by rwa [← parabolicEnergy_eq_lintegral_map])
  exact (MeasureTheory.ofReal_le_dimH_of_lintegral_edist_rpow_lt_top hs hF_meas
    (hν_F ▸ (measure_support_pos_of_isSupportedFiniteMeasure hμ).ne')
    (hν_F ▸ (measure_ne_top μ _)) hI).trans
    ((parabolicDim_def μ.support).symm.le.trans (parabolicDim_mono hKA))
/-- Finite `parabolicGrowth s μ < ⊤` on $\mu \in \mathcal{M}(A)$ gives
`ENNReal.ofReal s ≤ parabolicDim A`. -/
theorem le_parabolicDim_of_parabolicGrowth_lt_top {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin (n + 1)))} {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    (hμ : IsSupportedFiniteMeasure A μ) {s : ℝ} (hs : 0 ≤ s) (hgrowth : parabolicGrowth s μ < ⊤) :
    ENNReal.ofReal s ≤ parabolicDim A := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos; · simp
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  by_cases hle : s ≤ (ε : ℝ)
  · exact (ENNReal.ofReal_le_ofReal hle).trans (ENNReal.ofReal_coe_nnreal.le.trans le_add_self)
  · push Not at hle; let t : ℝ := s - (ε : ℝ); have ht_pos : 0 < t := sub_pos.mpr hle
    have hdim := le_parabolicDim_of_parabolicEnergy_lt_top hμ ht_pos.le
      (parabolicEnergy_lt_top_of_parabolicGrowth_lt_top hμ hgrowth ht_pos
        (sub_lt_self s (NNReal.coe_pos.mpr hε)))
    calc ENNReal.ofReal s = ENNReal.ofReal t + ε := by
          rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add ht_pos.le ε.coe_nonneg]
          dsimp [t]; ring_nf
      _ ≤ parabolicDim A + ε := add_le_add_left hdim ε
/-- Finite Euclidean $s$-energy on $\mu \in \mathcal{M}(A)$ gives `ENNReal.ofReal s ≤ dimH A`. -/
theorem le_dimH_of_euclideanEnergy_lt_top {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsSupportedFiniteMeasure A μ) {s : ℝ}
    (hs : 0 ≤ s) (hE : euclideanEnergy s μ < ⊤) : ENNReal.ofReal s ≤ dimH A := by
  obtain ⟨hK_comp, hKA, _, hμ_univ⟩ := isSupportedFiniteMeasure_iff.mp hμ
  have hI : (∫⁻ x in μ.support, ∫⁻ y in μ.support, edist x y ^ (-s) ∂μ ∂μ) < ⊤ :=
    ((lintegral_mono fun x ↦ lintegral_mono' Measure.restrict_le_self le_rfl).trans
      (lintegral_mono' Measure.restrict_le_self le_rfl)).trans_lt (euclideanEnergy_def s μ ▸ hE)
  exact (MeasureTheory.ofReal_le_dimH_of_lintegral_edist_rpow_lt_top hs
    hK_comp.isClosed.measurableSet (measure_support_pos_of_isSupportedFiniteMeasure hμ).ne'
    ((measure_mono (subset_univ _)).trans_lt hμ_univ).ne hI).trans (dimH_mono hKA)
/-- Euclidean Borel Frostman energy extraction for Borel $A \subseteq \mathbb{R}^d$ and
$0 < s < \dim_E A$. -/
theorem exists_isSupportedFiniteMeasure_euclideanEnergy_lt_top {d : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) {s : ℝ} (hs : 0 < s)
    (hlt : ENNReal.ofReal s < dimH A) :
    ∃ μ, IsSupportedFiniteMeasure A μ ∧ euclideanEnergy s μ < ⊤ := by
  have hfin : dimH A ≠ ⊤ := Real.dimH_ne_top A
  have hs_lt : s < (dimH A).toReal :=
    ENNReal.toReal_ofReal hs.le ▸ ENNReal.toReal_strict_mono hfin hlt
  let α : ℝ := (s + (dimH A).toReal) / 2; have hsα : s < α := by dsimp [α]; linarith
  have hα_pos : 0 < α := hs.trans hsα
  have hH_pos : 0 < μH[α] A := by
    let αnn : ℝ≥0 := ⟨α, hα_pos.le⟩
    have hα_lt : ENNReal.ofReal α < dimH A := ENNReal.ofReal_toReal hfin ▸
      (ENNReal.ofReal_lt_ofReal_iff (hs.trans hs_lt)).mpr (by dsimp [α]; linarith)
    exact (hausdorffMeasure_of_lt_dimH (d := αnn)
      (by rwa [ENNReal.ofReal_eq_coe_nnreal hα_pos.le] at hα_lt)) ▸ ENNReal.zero_lt_top
  obtain ⟨K, hK_comp, hKA, hK_Hpos⟩ :=
    MeasureTheory.exists_isCompact_subset_hausdorffMeasure_pos_of_analyticSet hα_pos.le
      hA.analyticSet hH_pos
  obtain ⟨μ, C, hfin_μ, hKc, hKmass, hFrost⟩ :=
    MeasureTheory.exists_frostmanMeasure_of_isCompact hα_pos.le hK_comp hK_Hpos
  refine ⟨μ, isSupportedFiniteMeasure_of_isCompact_compl_null hK_comp hKA hKc hKmass, ?_⟩
  rw [euclideanEnergy_def]
  exact lintegral_edist_rpow_lt_top_of_ball_le hFrost.const_ne_top.lt_top hs hsα fun x r hr0 ↦
    (hFrost.measure_ball_le_of_top x hr0.le).trans_eq (by rw [ENNReal.ofReal_rpow_of_pos hr0])
/-- Simultaneous Frostman growth and energy concentration by potential sublevel restriction. -/
theorem exists_isSupportedFiniteMeasure_parabolicGrowth_and_energy_lt_top {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin (n + 1)))} {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    (hμ : IsSupportedFiniteMeasure A μ) {s : ℝ} (hs : 0 < s) (hE : parabolicEnergy s μ < ⊤) :
    ∃ ν, IsSupportedFiniteMeasure A ν ∧ parabolicGrowth s ν < ⊤ ∧ parabolicEnergy s ν < ⊤ := by
  obtain ⟨hsupp_comp, hsuppA, hμA_pos, hμ_univ⟩ := isSupportedFiniteMeasure_iff.mp hμ
  have _ : IsFiniteMeasure μ := ⟨hμ_univ⟩
  have hu_pos : 0 < μ Set.univ := hμA_pos.trans_le (measure_mono (subset_univ A))
  let Φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ≥0∞ := fun p ↦ ∫⁻ q, parabolicKernel s (p - q) ∂μ
  let M : ℝ≥0∞ := 2 * parabolicEnergy s μ / μ Set.univ + 1
  have hM_ne_top : M ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.div_ne_top
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hE.ne) hu_pos.ne', ENNReal.one_ne_top⟩
  have hcont_ker : Continuous (parabolicKernel (n := n) s) := by
    rw [show parabolicKernel (n := n) s = fun u ↦ ENNReal.ofReal (parabolicNorm u) ^ (-s) from
      funext (parabolicKernel_def s)]
    exact ENNReal.continuous_rpow_const.comp
      (ENNReal.continuous_ofReal.comp (continuous_parabolicNorm n))
  let S : Set (EuclideanSpace ℝ (Fin (n + 1))) := {p | Φ p ≤ M}
  have hS_closed : IsClosed S := isSeqClosed_iff_isClosed.mp fun pm p hpm hp_tend ↦ by
    have hlim_q : ∀ q, liminf (fun m ↦ parabolicKernel s (pm m - q)) atTop =
        parabolicKernel s (p - q) := fun q ↦
      ((hcont_ker.comp (continuous_id.sub continuous_const)).tendsto p |>.comp hp_tend).liminf_eq
    calc Φ p = ∫⁻ q, liminf (fun m ↦ parabolicKernel s (pm m - q)) atTop ∂μ := by
          dsimp only [Φ]; simp_rw [← hlim_q]
      _ ≤ liminf (fun m ↦ Φ (pm m)) atTop := MeasureTheory.lintegral_liminf_le fun _ ↦
          hcont_ker.measurable.comp (measurable_const.sub measurable_id)
      _ ≤ M := (liminf_le_liminf (Eventually.of_forall hpm)).trans_eq (liminf_const M)
  let K' : Set (EuclideanSpace ℝ (Fin (n + 1))) := μ.support ∩ S
  have hK'_pos : 0 < μ K' := pos_iff_ne_zero.mpr fun hK'0 ↦ by
    have hS0 : μ S = 0 := measure_mono_null
      (fun x hx ↦ (em (x ∈ μ.support)).elim (fun hxs ↦ Or.inl ⟨hxs, hx⟩) Or.inr)
      (measure_union_null hK'0 Measure.measure_compl_support)
    have hSc_univ : μ Sᶜ = μ Set.univ := by
      simpa [hS0] using measure_add_measure_compl hS_closed.measurableSet (μ := μ)
    have hM_le : M * μ Set.univ ≤ parabolicEnergy s μ := hSc_univ ▸
      calc M * μ Sᶜ = ∫⁻ _ in Sᶜ, M ∂μ := by rw [lintegral_const, Measure.restrict_apply_univ]
        _ ≤ ∫⁻ p in Sᶜ, Φ p ∂μ :=
            setLIntegral_mono' hS_closed.measurableSet.compl fun _ hp ↦ le_of_lt (not_le.mp hp)
        _ ≤ parabolicEnergy s μ :=
            (parabolicEnergy_def s μ).symm ▸ lintegral_mono' Measure.restrict_le_self le_rfl
    have hgt : parabolicEnergy s μ < M * μ Set.univ := by
      dsimp only [M]; rw [add_mul, one_mul, ENNReal.div_mul_cancel hu_pos.ne' hμ_univ.ne]
      exact lt_of_le_of_lt (by rw [two_mul]; exact le_self_add)
        (ENNReal.lt_add_right (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hE.ne) hu_pos.ne')
    exact (hM_le.trans_lt hgt).false
  let ν : Measure (EuclideanSpace ℝ (Fin (n + 1))) := μ.restrict K'
  refine ⟨ν, isSupportedFiniteMeasure_restrict_of_isCompact (hsupp_comp.inter_right hS_closed)
    (inter_subset_left.trans hsuppA) hK'_pos, ?_, ?_⟩
  · refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hM_ne_top.lt_top :
      ENNReal.ofReal ((2 : ℝ) ^ s) * M < ⊤)
    rw [parabolicGrowth_def]; refine iSup_le fun p ↦ iSup_le ?_; rintro ⟨r, hr0⟩; dsimp only
    refine (ENNReal.div_le_iff_le_mul
      (Or.inl (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr0 s)).ne')
      (Or.inl ENNReal.ofReal_ne_top)).mpr ?_
    rcases (parabolicBall p r ∩ K').eq_empty_or_nonempty with hemp | ⟨p₀, hp₀B, hp₀K'⟩
    · simp [ν, Measure.restrict_apply (measurableSet_parabolicBall p r), hemp]
    · have hker_lb : ∀ q ∈ parabolicBall p r,
          ENNReal.ofReal (2 * r) ^ (-s) ≤ parabolicKernel s (p₀ - q) := fun q hqB ↦ by
        have hpq : parabolicNorm (p - q) < r := by
          rw [← neg_sub q p, parabolicNorm_neg]; exact mem_parabolicBall_iff.mp hqB
        have hdist : parabolicNorm (p₀ - q) ≤ 2 * r := by
          rw [show p₀ - q = (p₀ - p) + (p - q) by abel]
          linarith [parabolicNorm_add_le (p₀ - p) (p - q), mem_parabolicBall_iff.mp hp₀B]
        exact (parabolicKernel_def s (p₀ - q)).symm ▸ ENNReal.rpow_le_rpow_of_nonpos
          (ENNReal.ofReal_le_ofReal hdist) (neg_nonpos.mpr hs.le)
      have hball_M : ENNReal.ofReal (2 * r) ^ (-s) * μ (parabolicBall p r) ≤ M :=
        calc ENNReal.ofReal (2 * r) ^ (-s) * μ (parabolicBall p r)
            = ∫⁻ _ in parabolicBall p r, ENNReal.ofReal (2 * r) ^ (-s) ∂μ := by
              rw [lintegral_const, Measure.restrict_apply_univ]
          _ ≤ ∫⁻ q in parabolicBall p r, parabolicKernel s (p₀ - q) ∂μ :=
              setLIntegral_mono' (measurableSet_parabolicBall p r) hker_lb
          _ ≤ M := (lintegral_mono' Measure.restrict_le_self le_rfl).trans hp₀K'.2
      have h2rs : ENNReal.ofReal ((2 * r) ^ s) * ENNReal.ofReal (2 * r) ^ (-s) = 1 := by
        rw [← ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.rpow_add _ _
          (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top,
          add_neg_cancel, ENNReal.rpow_zero]
      calc ν (parabolicBall p r) ≤ μ (parabolicBall p r) := Measure.restrict_apply_le K' _
        _ = ENNReal.ofReal ((2 * r) ^ s) *
              (ENNReal.ofReal (2 * r) ^ (-s) * μ (parabolicBall p r)) := by
            rw [← mul_assoc, h2rs, one_mul]
        _ ≤ ENNReal.ofReal ((2 * r) ^ s) * M := mul_le_mul_right hball_M _
        _ = ENNReal.ofReal ((2 : ℝ) ^ s) * M * ENNReal.ofReal (r ^ s) := by
            rw [Real.mul_rpow zero_le_two hr0.le, ENNReal.ofReal_mul (by positivity)]; ring
  · refine lt_of_le_of_lt ?_ hE; rw [parabolicEnergy_def, parabolicEnergy_def]
    exact (lintegral_mono fun p ↦ lintegral_mono' Measure.restrict_le_self le_rfl).trans
      (lintegral_mono' Measure.restrict_le_self le_rfl)
/-! ### 4. Three-Way Supremum Characterizations of Parabolic Hausdorff Dimension -/
private lemma parabolicDim_le_iSup_parabolicGrowth_and_energy {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hA : MeasurableSet A) :
    parabolicDim A ≤ ⨆ (s : {s : ℝ // 0 < s})
      (_ : ∃ μ, IsSupportedFiniteMeasure A μ ∧ parabolicGrowth s.1 μ < ⊤ ∧
        parabolicEnergy s.1 μ < ⊤), ENNReal.ofReal s.1 := by
  have hfin : parabolicDim A ≠ ⊤ := ne_top_of_le_ne_top
    (parabolicDim_univ n ▸ ENNReal.add_ne_top.mpr
      ⟨ENNReal.natCast_ne_top n, ENNReal.ofNat_ne_top⟩) (parabolicDim_mono (subset_univ A))
  rcases eq_or_ne (parabolicDim A) 0 with h0 | hpos; · simp [h0]
  set d : ℝ := (parabolicDim A).toReal; have hd_pos : 0 < d := ENNReal.toReal_pos hpos hfin
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  by_cases hle : d ≤ (ε : ℝ)
  · exact ((ENNReal.ofReal_toReal hfin).symm.le.trans (ENNReal.ofReal_le_ofReal hle)).trans
      (ENNReal.ofReal_coe_nnreal.le.trans le_add_self)
  · push Not at hle; let s₀ : {s : ℝ // 0 < s} := ⟨d - (ε : ℝ), sub_pos.mpr hle⟩
    let α : ℝ := d - (ε : ℝ) / 2
    have hs₀_lt_α : s₀.1 < α := by dsimp [s₀, α]; linarith [NNReal.coe_pos.mpr hε]
    have hα_lt : ENNReal.ofReal α < parabolicDim A := ENNReal.ofReal_toReal hfin ▸
      (ENNReal.ofReal_lt_ofReal_iff hd_pos).mpr (by dsimp [α]; linarith [NNReal.coe_pos.mpr hε])
    obtain ⟨μ, hμ, hgrowth_α⟩ :=
      exists_isSupportedFiniteMeasure_parabolicGrowth_lt_top hA (s₀.2.trans hs₀_lt_α) hα_lt
    obtain ⟨ν, hν, hgrowth_ν, hE_ν⟩ :=
      exists_isSupportedFiniteMeasure_parabolicGrowth_and_energy_lt_top hμ s₀.2
        (parabolicEnergy_lt_top_of_parabolicGrowth_lt_top hμ hgrowth_α s₀.2 hs₀_lt_α)
    have hle_sup : ENNReal.ofReal s₀.1 ≤ _ :=
      le_iSup₂ (f := fun (s : {s : ℝ // 0 < s})
        (_ : ∃ μ, IsSupportedFiniteMeasure A μ ∧ parabolicGrowth s.1 μ < ⊤ ∧
          parabolicEnergy s.1 μ < ⊤) ↦ ENNReal.ofReal s.1) s₀ ⟨ν, hν, hgrowth_ν, hE_ν⟩
    calc parabolicDim A = ENNReal.ofReal s₀.1 + ε := by
          rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_coe_nnreal,
            ← ENNReal.ofReal_add s₀.2.le ε.coe_nonneg]
          change ENNReal.ofReal d = _; dsimp [s₀]; ring_nf
      _ ≤ _ + ε := add_le_add_left hle_sup ε
/-- Frostman upper-density characterization of `parabolicDim A` for Borel sets. -/
theorem parabolicDim_eq_iSup_parabolicGrowth {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hA : MeasurableSet A) :
    parabolicDim A = ⨆ (s : {s : ℝ // 0 < s})
      (_ : ∃ μ, IsSupportedFiniteMeasure A μ ∧ parabolicGrowth s.1 μ < ⊤), ENNReal.ofReal s.1 :=
  le_antisymm ((parabolicDim_le_iSup_parabolicGrowth_and_energy hA).trans
    (iSup_mono fun _ ↦ iSup_le fun ⟨μ, hμ, hgrowth, _⟩ ↦ le_iSup_of_le ⟨μ, hμ, hgrowth⟩ le_rfl))
    (iSup₂_le fun s ⟨_, hμ, hgrowth⟩ ↦
      le_parabolicDim_of_parabolicGrowth_lt_top hμ s.2.le hgrowth)
/-- Parabolic Riesz-energy characterization of `parabolicDim A` for Borel sets. -/
theorem parabolicDim_eq_iSup_parabolicEnergy {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hA : MeasurableSet A) :
    parabolicDim A = ⨆ (s : {s : ℝ // 0 < s})
      (_ : ∃ μ, IsSupportedFiniteMeasure A μ ∧ parabolicEnergy s.1 μ < ⊤), ENNReal.ofReal s.1 :=
  le_antisymm ((parabolicDim_le_iSup_parabolicGrowth_and_energy hA).trans
    (iSup_mono fun _ ↦ iSup_le fun ⟨μ, hμ, _, hE⟩ ↦ le_iSup_of_le ⟨μ, hμ, hE⟩ le_rfl))
    (iSup₂_le fun s ⟨_, hμ, hE⟩ ↦ le_parabolicDim_of_parabolicEnergy_lt_top hμ s.2.le hE)
/-- Simultaneous Frostman growth and Riesz-energy characterization of `parabolicDim A` for Borel
sets. -/
theorem parabolicDim_eq_iSup_parabolicGrowth_and_energy {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hA : MeasurableSet A) :
    parabolicDim A = ⨆ (s : {s : ℝ // 0 < s})
      (_ : ∃ μ, IsSupportedFiniteMeasure A μ ∧ parabolicGrowth s.1 μ < ⊤ ∧
        parabolicEnergy s.1 μ < ⊤), ENNReal.ofReal s.1 :=
  le_antisymm (parabolicDim_le_iSup_parabolicGrowth_and_energy hA)
    (iSup₂_le fun s ⟨_, hμ, hgrowth, _⟩ ↦
      le_parabolicDim_of_parabolicGrowth_lt_top hμ s.2.le hgrowth)
end Papers.arxiv_2606_27191
