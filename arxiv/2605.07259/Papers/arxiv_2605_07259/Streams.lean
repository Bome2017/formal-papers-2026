module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liron Cohen, Tomer Samara,
   "Evidence-Tracked Tape Semantics for Probabilistic Computation", arXiv:2605.07259,
   https://arxiv.org/abs/2605.07259. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_07259.TapeModel
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Stream Tapes, Von Neumann Unbiasing, and Splitting for Independence

This module formalizes the infinite bit-stream tape instantiation, von Neumann's unbiasing
procedure via tape-symmetry transport, and the even/odd and `k`-ary stream-splitting discipline
from Section 4 and the Appendix of Liron Cohen and Tomer Samara, *Evidence-Tracked Tape Semantics
for Probabilistic Computation* (`arXiv:2605.07259`), under standard Lean axioms.

Instantiating the abstract random-tape space `(R, Σ)` by infinite binary streams
`StreamTape := ℕ → Fin 2` equipped with the fair coin product probability measure
`fairStreamMeasure` supports both unbounded consumption of randomness and canonical
measure-preserving stream-splitting maps. Von Neumann's pair-scanning procedure `vonNeumann`
illustrates how quantitative fairness (`1 / 2`) is derived by transporting evidence and truth
values along the bit-flip involution `bitFlip` before numeric expectation extraction. The even/odd
splitting map `tapeSplit` and its `k`-ary generalization `tapeSplitK` push `fairStreamMeasure`
forward to product measures, turning sequential composition along split sub-tapes (`splitBind`)
into independent execution governed by the law-convolution formula, whereas ordinary monadic bind
reuses the same tape and fails to commute with taking outcome laws.

## Main declarations

* `Papers.«arxiv-2605.07259».StreamTape`, `Papers.«arxiv-2605.07259».prefixCylinder`,
  `Papers.«arxiv-2605.07259».measurableSpace_streamTape_eq_generateFrom_prefixCylinder`,
  `Papers.«arxiv-2605.07259».fairBitMeasure`, and `Papers.«arxiv-2605.07259».fairStreamMeasure`:
  infinite binary stream tapes `R = {0, 1}^ℕ`, prefix cylinder sets `[w]`, generation of the
  product `σ`-algebra by prefix cylinders, the fair single-bit measure, and the fair coin product
  measure uniquely determined by `μ([w]) = (1 / 2)^|w|`.
* `Papers.«arxiv-2605.07259».CoinVal`, `Papers.«arxiv-2605.07259».vonNeumannRun`,
  `Papers.«arxiv-2605.07259».vonNeumann`, `Papers.«arxiv-2605.07259».bitFlip`, and
  `Papers.«arxiv-2605.07259».coinSwap`: observable coin outcomes `{H, T}`, von Neumann's unbounded
  pair-scanning tape computation with explicit cylinder-union fibers, and the involutive bit-flip
  tape symmetry `vonNeumann (bitFlip r) = coinSwap (vonNeumann r)`.
* `Papers.«arxiv-2605.07259».vnAlphaH`, `Papers.«arxiv-2605.07259».vnAlphaT`,
  `Papers.«arxiv-2605.07259».reindexOmegaMeas_bitFlip_vnAlphaH`,
  `Papers.«arxiv-2605.07259».entails_efTape_of_realizesBitFlip`,
  `Papers.«arxiv-2605.07259».map_bitFlip_fairStreamMeasure`,
  `Papers.«arxiv-2605.07259».fairStreamMeasure_vonNeumann_bot`, and
  `Papers.«arxiv-2605.07259».coe_expectExtract_vnAlphaH`: crisp postcondition truth values for
  von Neumann outcomes, reindexing and uniform evidence transport along `bitFlip`, measure
  preservation of `bitFlip`, almost-sure termination, and extracted fairness `1 / 2`.
* `Papers.«arxiv-2605.07259».streamSplitK`, `Papers.«arxiv-2605.07259».tapeSplitK`,
  `Papers.«arxiv-2605.07259».map_streamSplitK_infinitePi`,
  `Papers.«arxiv-2605.07259».map_tapeSplitK_fairStreamMeasure`,
  `Papers.«arxiv-2605.07259».evenTape`, `Papers.«arxiv-2605.07259».oddTape`,
  `Papers.«arxiv-2605.07259».tapeSplit`,
  `Papers.«arxiv-2605.07259».map_tapeSplit_fairStreamMeasure`, and
  `Papers.«arxiv-2605.07259».indepFun_evenTape_oddTape`: general `k`-ary and binary even/odd
  stream splitting, pushforward product-measure theorems, and independence of `evenTape` and
  `oddTape`.
* `Papers.«arxiv-2605.07259».streamLaw`, `Papers.«arxiv-2605.07259».liftWithDivTapeM`,
  `Papers.«arxiv-2605.07259».splitBind`, `Papers.«arxiv-2605.07259».streamLaw_splitBind_apply`,
  `Papers.«arxiv-2605.07259».streamLaw_real_splitBind_apply`,
  `Papers.«arxiv-2605.07259».streamLaw_real_splitBind_image_val`,
  `Papers.«arxiv-2605.07259».exists_streamLaw_bind_ne_splitBind`, and
  `Papers.«arxiv-2605.07259».entails_efTape_of_realizesTapeSplit`: pushforward laws on streams,
  fresh-randomness sequencing `splitBind`, the integral and countable-sum law-sequencing formulas,
  separation from ordinary monadic `TapeM.bind`, and two-tape-to-one-tape entailment transport.

## Source correspondence

* `\label{sec:tape:streams}` (introductory paragraphs) — `StreamTape`, `prefixCylinder`,
  `measurableSpace_streamTape_eq_generateFrom_prefixCylinder`, `fairBitMeasure`,
  `fairStreamMeasure`, `fairStreamMeasure_prefixCylinder`, `eq_fairStreamMeasure_of_prefixCylinder`,
  and `fairStreamMeasure_singleton`.
* Section 4.1 (von Neumann unbiasing) — `CoinVal`, `vonNeumannRun`, `vonNeumannRun_preimage_val_H`,
  `vonNeumannRun_preimage_val_T`, `vonNeumannRun_preimage_bot`, `vonNeumann`, `bitFlip`,
  `coinSwap`, `vonNeumann_bitFlip`, `vnAlphaH`, `vnAlphaT`, `vnAlphaH_bitFlip`,
  `reindexOmegaMeas_bitFlip_vnAlphaH`, `entails_efTape_of_realizesBitFlip`,
  `map_bitFlip_fairStreamMeasure`, `expectExtract_comp_bitFlip`,
  `expectExtract_vnAlphaH_eq_vnAlphaT`, `fairStreamMeasure_vonNeumann_bot`,
  `coe_expectExtract_vnAlphaH_add_vnAlphaT`, `coe_expectExtract_vnAlphaH`, and
  `coe_expectExtract_vnAlphaT`.
* Section 4.2 and `\label{lem:split-product}` (with Appendix proof) — `streamLaw`, `evenTape`,
  `oddTape`, `tapeSplit`, `streamSplitK`, `tapeSplitK`, `map_streamSplitK_infinitePi`,
  `map_tapeSplitK_fairStreamMeasure`, `map_tapeSplit_fairStreamMeasure`,
  `map_evenTape_fairStreamMeasure`, `map_oddTape_fairStreamMeasure`, `indepFun_evenTape_oddTape`,
  `entails_efTape_of_realizesTapeSplit`, and `entails_efTape_of_realizesTapeSplitK`.
* `\label{prop:law-split-seq}` — `liftWithDivTapeM`, `splitBind`, `streamLaw_splitBind_apply`,
  `streamLaw_real_splitBind_apply`, `streamLaw_real_splitBind_image_val`, and
  `exists_streamLaw_bind_ne_splitBind`.
-/

@[expose] public section

namespace Papers.arxiv_2605_07259

open MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

universe u v w

/-! ### 1. Infinite bit-stream tapes, prefix cylinders, and the fair coin product measure -/

/-- Infinite binary stream tape space `R = {0, 1}^ℕ`, represented as `ℕ → Fin 2` with the
canonical product `σ`-algebra. -/
abbrev StreamTape : Type := ℕ → Fin 2

/-- Prefix cylinder set `[w] ⊆ StreamTape` associated to a finite binary word `w : List (Fin 2)`,
consisting of all infinite bit streams whose first `w.length` coordinates match `w`. -/
def prefixCylinder (w : List (Fin 2)) : Set StreamTape :=
  {r : StreamTape | ∀ (i : ℕ) (hi : i < w.length), r i = w[i]}

/-- Unfolding characterization of membership in `prefixCylinder w`. -/
@[simp, grind =]
theorem mem_prefixCylinder_iff {w : List (Fin 2)} {r : StreamTape} :
    r ∈ prefixCylinder w ↔ ∀ (i : ℕ) (hi : i < w.length), r i = w[i] :=
  Iff.rfl

/-- Defining equation for `prefixCylinder`. -/
theorem prefixCylinder_def (w : List (Fin 2)) :
    prefixCylinder w = {r : StreamTape | ∀ (i : ℕ) (hi : i < w.length), r i = w[i]} :=
  rfl

/-- The empty word `[]` determines the full stream space `Set.univ`. -/
@[simp, grind =]
theorem prefixCylinder_nil : prefixCylinder ([] : List (Fin 2)) = Set.univ := by
  ext r; simp [prefixCylinder]

/-- Appending a single bit `b` restricts `prefixCylinder w` by fixing coordinate `w.length` to
`b`. -/
theorem prefixCylinder_append_singleton (w : List (Fin 2)) (b : Fin 2) :
    prefixCylinder (w ++ [b]) = prefixCylinder w ∩ {r : StreamTape | r w.length = b} := by
  ext r
  simp only [mem_prefixCylinder_iff, List.length_append, List.length_singleton, Set.mem_inter_iff,
    Set.mem_ofPred_eq]
  refine ⟨fun h ↦ ⟨fun i hi ↦ ?_, by simpa using h w.length (Nat.lt_succ_self w.length)⟩,
    fun ⟨hw, hb⟩ i hi ↦ ?_⟩
  · simpa [List.getElem_append_left hi] using h i (Nat.lt_trans hi (Nat.lt_succ_self _))
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · simpa [List.getElem_append_left hlt] using hw i hlt
    · simpa using hb

/-- Express `prefixCylinder w` as a finite coordinate box `Set.pi (Finset.range w.length) ...`. -/
theorem prefixCylinder_eq_pi (w : List (Fin 2)) :
    prefixCylinder w =
      Set.pi (Finset.range w.length)
        (fun i : ℕ ↦ if hi : i < w.length then ({w[i]} : Set (Fin 2)) else Set.univ) := by
  ext r
  simp only [mem_prefixCylinder_iff, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
  refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
  · rw [dite_eq_left hi, Set.mem_singleton_iff]
    exact h i hi
  · have hmem := h i hi
    rwa [dite_eq_left hi, Set.mem_singleton_iff] at hmem

/-- Every prefix cylinder set `[w]` is measurable in the product `σ`-algebra on `StreamTape`. -/
theorem measurableSet_prefixCylinder (w : List (Fin 2)) : MeasurableSet (prefixCylinder w) := by
  rw [prefixCylinder_eq_pi]
  exact MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦
    DiscreteMeasurableSpace.forall_measurableSet _

/-- Monotonicity of prefix cylinders: if `u` is a prefix of `v`, then `[v] ⊆ [u]`. -/
theorem prefixCylinder_anti_of_isPrefix {u v : List (Fin 2)} (h : u <+: v) :
    prefixCylinder v ⊆ prefixCylinder u := by
  rcases h with ⟨t, rfl⟩
  intro r hr i hi
  have hiv : i < (u ++ t).length := by simp [Nat.lt_add_right t.length hi]
  simpa [List.getElem_append_left hi] using hr i hiv

private theorem prefixCylinder_inter_of_le {u v : List (Fin 2)} (hlen : u.length ≤ v.length) :
    prefixCylinder u ∩ prefixCylinder v = prefixCylinder v ∨
      prefixCylinder u ∩ prefixCylinder v = ∅ := by
  by_cases hagree : ∀ (i : ℕ) (hi : i < u.length), u[i] = v[i]'(Nat.lt_of_lt_of_le hi hlen)
  · left
    refine Set.inter_eq_right.mpr fun r hr i hi ↦ ?_
    rw [hagree i hi]
    exact hr i (Nat.lt_of_lt_of_le hi hlen)
  · right
    push Not at hagree
    rcases hagree with ⟨i, hi, hne⟩
    ext r
    simp only [Set.mem_inter_iff, mem_prefixCylinder_iff, Set.mem_empty_iff_false, iff_false,
      not_and]
    exact fun hru hrv ↦ hne ((hru i hi).symm.trans (hrv i (Nat.lt_of_lt_of_le hi hlen)))

/-- Intersection dichotomy for prefix cylinders: for any two words `u, v`, either one is a prefix
of the other (so their cylinder intersection is the longer cylinder), or they disagree at some
index and their cylinder intersection is empty. -/
theorem prefixCylinder_inter_dichotomy (u v : List (Fin 2)) :
    prefixCylinder u ∩ prefixCylinder v = prefixCylinder u ∨
      prefixCylinder u ∩ prefixCylinder v = prefixCylinder v ∨
      prefixCylinder u ∩ prefixCylinder v = ∅ := by
  rcases le_total u.length v.length with huv | hvu
  · exact Or.inr (prefixCylinder_inter_of_le huv)
  · rcases prefixCylinder_inter_of_le hvu with hu | hemp
    · exact Or.inl ((Set.inter_comm _ _).trans hu)
    · exact Or.inr (Or.inr ((Set.inter_comm _ _).trans hemp))

/-- The family `Set.range prefixCylinder` of all prefix cylinders forms a `π`-system on
`StreamTape`: any nonempty intersection of two prefix cylinders is again a prefix cylinder. -/
theorem isPiSystem_range_prefixCylinder :
    IsPiSystem (Set.range prefixCylinder) := by
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ hne
  rcases prefixCylinder_inter_dichotomy u v with hu | hv | hemp
  · exact ⟨u, hu.symm⟩
  · exact ⟨v, hv.symm⟩
  · rw [hemp] at hne
    exact (Set.not_nonempty_empty hne).elim

private theorem eval_eq_iUnion_prefixCylinder (n : ℕ) (b : Fin 2) :
    {r : StreamTape | r n = b} =
      ⋃ f : Fin n → Fin 2, prefixCylinder (List.ofFn f ++ [b]) := by
  ext r
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_prefixCylinder_iff]
  refine ⟨fun hr ↦ ⟨fun i : Fin n ↦ r i.1, fun i hi ↦ ?_⟩, fun ⟨f, hf⟩ ↦ ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp (by simpa using hi : i < n + 1) with hlt | rfl
    · have hlt_len : i < (List.ofFn (fun j : Fin n ↦ r j.1)).length := by simpa using hlt
      rw [List.getElem_append_left hlt_len]
      simp
    · simpa using hr
  · simpa using hf n (by simp : n < (List.ofFn f ++ [b]).length)

/-- The product `σ`-algebra on `StreamTape = ℕ → Fin 2` coincides with the `σ`-algebra generated
by all prefix cylinder sets `[w]`. -/
theorem measurableSpace_streamTape_eq_generateFrom_prefixCylinder :
    (inferInstance : MeasurableSpace StreamTape) =
      MeasurableSpace.generateFrom (Set.range prefixCylinder) := by
  apply le_antisymm
  · rw [MeasurableSpace.pi_eq_generateFrom_projections]
    refine MeasurableSpace.generateFrom_le ?_
    rintro B ⟨n, A, _, rfl⟩
    have hdecomp : (Function.eval n ⁻¹' A : Set StreamTape) = ⋃ b ∈ A, {r | r n = b} := by
      ext r; simp
    rw [hdecomp]
    refine MeasurableSet.biUnion (Set.to_countable A) fun b _ ↦ ?_
    rw [eval_eq_iUnion_prefixCylinder n b]
    exact MeasurableSet.iUnion fun f ↦
      MeasurableSpace.measurableSet_generateFrom ⟨List.ofFn f ++ [b], rfl⟩
  · refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨w, rfl⟩
    exact measurableSet_prefixCylinder w

/-- Fair single-bit probability measure `(1 / 2) • (δ_0 + δ_1)` on `Fin 2`. -/
noncomputable def fairBitMeasure : Measure (Fin 2) :=
  (1 / 2 : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 1)

/-- `fairBitMeasure` is a probability measure on `Fin 2`. -/
instance instIsProbabilityMeasureFairBitMeasure : IsProbabilityMeasure fairBitMeasure where
  measure_univ := by
    rw [fairBitMeasure, smul_apply, FunLike.coe_add, Pi.add_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul, one_div, one_add_one_eq_two, ENNReal.inv_mul_cancel (by simp) (by simp)]

/-- Point mass of `fairBitMeasure` on either bit `b : Fin 2` is `1 / 2`. -/
@[simp, grind =]
theorem fairBitMeasure_singleton (b : Fin 2) :
    fairBitMeasure {b} = 1 / 2 := by
  fin_cases b <;>
  · rw [fairBitMeasure, smul_apply, FunLike.coe_add, Pi.add_apply,
      Measure.dirac_apply' _ (MeasurableSet.singleton _),
      Measure.dirac_apply' _ (MeasurableSet.singleton _)]
    simp [Set.indicator]

/-- Real-valued singleton mass of `fairBitMeasure` on either bit `b : Fin 2` is `1 / 2`. -/
@[simp, grind =]
theorem fairBitMeasure_real_singleton (b : Fin 2) :
    fairBitMeasure.real {b} = 1 / 2 := by
  rw [Measure.real, fairBitMeasure_singleton]
  norm_num

/-- Fair coin stream product probability measure `μ = ⨂_{n ∈ ℕ} fairBitMeasure` on `StreamTape`. -/
noncomputable def fairStreamMeasure : Measure StreamTape :=
  Measure.infinitePi (fun _ : ℕ ↦ fairBitMeasure)

/-- `fairStreamMeasure` is a probability measure on `StreamTape`. -/
instance instIsProbabilityMeasureFairStreamMeasure : IsProbabilityMeasure fairStreamMeasure := by
  change IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ ↦ fairBitMeasure))
  infer_instance

/-- Under `fairStreamMeasure`, every prefix cylinder `[w]` has measure `(1 / 2) ^ w.length`. -/
@[simp, grind =]
theorem fairStreamMeasure_prefixCylinder (w : List (Fin 2)) :
    fairStreamMeasure (prefixCylinder w) = (1 / 2 : ℝ≥0∞) ^ w.length := by
  rw [fairStreamMeasure, prefixCylinder_eq_pi,
    Measure.infinitePi_pi (fun _ : ℕ ↦ fairBitMeasure)
      (fun _ _ ↦ DiscreteMeasurableSpace.forall_measurableSet _)]
  have hcongr :
      ∏ i ∈ Finset.range w.length,
        fairBitMeasure (if hi : i < w.length then ({w[i]} : Set (Fin 2)) else Set.univ) =
      ∏ _i ∈ Finset.range w.length, (1 / 2 : ℝ≥0∞) :=
    Finset.prod_congr rfl fun i hi ↦ by simp [Finset.mem_range.mp hi]
  rw [hcongr, Finset.prod_const, Finset.card_range]

/-- Real-valued measure of a prefix cylinder `[w]` under `fairStreamMeasure` is `(1 / 2)^|w|`. -/
@[simp, grind =]
theorem fairStreamMeasure_real_prefixCylinder (w : List (Fin 2)) :
    fairStreamMeasure.real (prefixCylinder w) = (1 / 2 : ℝ) ^ w.length := by
  rw [Measure.real, fairStreamMeasure_prefixCylinder, ENNReal.toReal_pow]
  norm_num

/-- Uniqueness of the fair coin product measure: any measure `ν` on `StreamTape` assigning mass
`(1 / 2) ^ w.length` to every prefix cylinder `[w]` equals `fairStreamMeasure`. -/
theorem eq_fairStreamMeasure_of_prefixCylinder {ν : Measure StreamTape}
    (hν : ∀ w : List (Fin 2), ν (prefixCylinder w) = (1 / 2 : ℝ≥0∞) ^ w.length) :
    ν = fairStreamMeasure := by
  symm
  refine ext_of_generate_finite (Set.range prefixCylinder)
    measurableSpace_streamTape_eq_generateFrom_prefixCylinder
    isPiSystem_range_prefixCylinder ?_ ?_
  · rintro _ ⟨w, rfl⟩
    rw [fairStreamMeasure_prefixCylinder, hν w]
  · have huniv := hν []
    simp only [prefixCylinder_nil, List.length_nil, pow_zero] at huniv
    rw [measure_univ, huniv]

/-- Every individual stream `r : StreamTape` (for instance the constant-zero stream `fun _ ↦ 0`)
has `fairStreamMeasure`-measure `0`. -/
@[simp, grind =]
theorem fairStreamMeasure_singleton (r : StreamTape) :
    fairStreamMeasure {r} = 0 := by
  refine nonpos_iff_eq_zero.mp ?_
  refine ge_of_tendsto' (x := Filter.atTop)
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 / 2) (by norm_num)) fun n ↦ ?_
  let w : List (Fin 2) := List.ofFn (fun i : Fin n ↦ r i.1)
  have hsub : ({r} : Set StreamTape) ⊆ prefixCylinder w := fun r' hr' i hi ↦ by
    rw [Set.mem_singleton_iff.mp hr']; simp [w]
  exact (measure_mono hsub).trans_eq (by simp [w])

/-! ### 2. Section 4.1: Von Neumann unbiasing via tape symmetry and extraction -/

/-- Observable two-sided coin outcomes `Val = {H, T}` for von Neumann's unbiasing procedure. -/
inductive CoinVal : Type
  /-- Heads outcome `H` (produced on first unequal pair `01`). -/
  | H : CoinVal
  /-- Tails outcome `T` (produced on first unequal pair `10`). -/
  | T : CoinVal
  deriving DecidableEq

namespace CoinVal

/-- Canonical equivalence between `CoinVal` and `Bool`. -/
def equivBool : CoinVal ≃ Bool where
  toFun | .H => true | .T => false
  invFun | true => .H | false => .T
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by rintro (_ | _) <;> rfl

/-- Finite enumeration of `CoinVal`. -/
instance instFintype : Fintype CoinVal := Fintype.ofEquiv Bool equivBool.symm

/-- Countability of `CoinVal`. -/
instance instCountable : Countable CoinVal := equivBool.injective.countable

/-- Discrete measurable space on `CoinVal`. -/
instance instMeasurableSpace : MeasurableSpace CoinVal := ⊤

/-- `CoinVal` is a discrete measurable space. -/
instance instDiscreteMeasurableSpace : DiscreteMeasurableSpace CoinVal := ⟨fun _ ↦ trivial⟩

end CoinVal

/-- Underlying evaluation map `vn : StreamTape → WithDiv CoinVal` of von Neumann's unbiasing
procedure: scanning consecutive pairs `(r (2 * k), r (2 * k + 1))`, return `H` if the first pair
with unequal bits is `(0, 1)`, `T` if it is `(1, 0)`, and `⊥` if every pair has equal bits. -/
noncomputable def vonNeumannRun (r : StreamTape) : WithDiv CoinVal := by
  classical
  exact if h : ∃ k : ℕ, r (2 * k) ≠ r (2 * k + 1) then
    if r (2 * Nat.find h) = 0 then .val .H else .val .T
  else .bot

private theorem fin2_eq_one_of_ne_zero {b : Fin 2} (hb : b ≠ 0) : b = 1 := by
  fin_cases b
  · exact (hb rfl).elim
  · rfl

private theorem fin2_eq_zero_of_ne_one {b : Fin 2} (hb : b ≠ 1) : b = 0 := by
  fin_cases b
  · rfl
  · exact (hb rfl).elim

/-- Explicit cylinder-union characterization of the `H`-fiber of `vonNeumannRun`: a stream yields
`H` if and only if for some `k : ℕ`, the first `k` pairs are equal (`00` or `11`) and the `k`-th
pair is `(0, 1)`. -/
theorem vonNeumannRun_preimage_val_H :
    vonNeumannRun ⁻¹' ({.val .H} : Set (WithDiv CoinVal)) =
      ⋃ k : ℕ,
        {r : StreamTape |
          (∀ j < k, r (2 * j) = r (2 * j + 1)) ∧ r (2 * k) = 0 ∧ r (2 * k + 1) = 1} := by
  classical
  ext r
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_ofPred_eq,
    vonNeumannRun]
  constructor
  · intro hr
    split_ifs at hr with hex hzero
    · refine ⟨Nat.find hex, fun j hj ↦ not_ne_iff.mp (Nat.find_min hex hj), hzero, ?_⟩
      have hne : r (2 * Nat.find hex) ≠ r (2 * Nat.find hex + 1) := Nat.find_spec hex
      rw [hzero] at hne
      exact fin2_eq_one_of_ne_zero hne.symm
    · cases hr
  · rintro ⟨k, hprev, hk0, hk1⟩
    have hne : r (2 * k) ≠ r (2 * k + 1) := by simp [hk0, hk1]
    have hex : ∃ m : ℕ, r (2 * m) ≠ r (2 * m + 1) := ⟨k, hne⟩
    have hfind : Nat.find hex = k :=
      (Nat.find_eq_iff hex).mpr ⟨hne, fun j hj ↦ not_not.mpr (hprev j hj)⟩
    rw [dite_eq_left hex, hfind, ite_eq_left hk0]

/-- Explicit cylinder-union characterization of the `T`-fiber of `vonNeumannRun`: a stream yields
`T` if and only if for some `k : ℕ`, the first `k` pairs are equal (`00` or `11`) and the `k`-th
pair is `(1, 0)`. -/
theorem vonNeumannRun_preimage_val_T :
    vonNeumannRun ⁻¹' ({.val .T} : Set (WithDiv CoinVal)) =
      ⋃ k : ℕ,
        {r : StreamTape |
          (∀ j < k, r (2 * j) = r (2 * j + 1)) ∧ r (2 * k) = 1 ∧ r (2 * k + 1) = 0} := by
  classical
  ext r
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_ofPred_eq,
    vonNeumannRun]
  constructor
  · intro hr
    split_ifs at hr with hex hzero
    · cases hr
    · refine ⟨Nat.find hex, fun j hj ↦ not_ne_iff.mp (Nat.find_min hex hj),
        fin2_eq_one_of_ne_zero hzero, ?_⟩
      have hne : r (2 * Nat.find hex) ≠ r (2 * Nat.find hex + 1) := Nat.find_spec hex
      rw [fin2_eq_one_of_ne_zero hzero] at hne
      exact fin2_eq_zero_of_ne_one hne.symm
  · rintro ⟨k, hprev, hk1, hk0⟩
    have hne : r (2 * k) ≠ r (2 * k + 1) := by simp [hk1, hk0]
    have hex : ∃ m : ℕ, r (2 * m) ≠ r (2 * m + 1) := ⟨k, hne⟩
    have hfind : Nat.find hex = k :=
      (Nat.find_eq_iff hex).mpr ⟨hne, fun j hj ↦ not_not.mpr (hprev j hj)⟩
    have hnot0 : r (2 * k) ≠ 0 := by simp [hk1]
    rw [dite_eq_left hex, hfind, ite_eq_right hnot0]

/-- Explicit intersection characterization of the divergence fiber of `vonNeumannRun`: a stream
diverges if and only if every consecutive pair `(r (2 * k), r (2 * k + 1))` consists of equal
bits. -/
theorem vonNeumannRun_preimage_bot :
    vonNeumannRun ⁻¹' ({.bot} : Set (WithDiv CoinVal)) =
      ⋂ k : ℕ, {r : StreamTape | r (2 * k) = r (2 * k + 1)} := by
  classical
  ext r
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq,
    vonNeumannRun]
  constructor
  · intro hr k
    split_ifs at hr with hex hzero
    push Not at hex
    exact hex k
  · intro hall
    have hno : ¬ ∃ k : ℕ, r (2 * k) ≠ r (2 * k + 1) := fun ⟨k, hk⟩ ↦ hk (hall k)
    rw [dite_eq_right hno]

private theorem measurableSet_pair_eq_lt (k : ℕ) :
    MeasurableSet {r : StreamTape | ∀ j < k, r (2 * j) = r (2 * j + 1)} := by
  have heq :
      {r : StreamTape | ∀ j < k, r (2 * j) = r (2 * j + 1)} =
        ⋂ j ∈ Finset.range k, {r : StreamTape | r (2 * j) = r (2 * j + 1)} := by
    ext r; simp
  rw [heq]
  exact Finset.measurableSet_biInter _ fun j _ ↦
    measurableSet_eq_fun (measurable_pi_apply (2 * j)) (measurable_pi_apply (2 * j + 1))

/-- Measurability of `vonNeumannRun : StreamTape → WithDiv CoinVal` with respect to the product
`σ`-algebra on `StreamTape` and the discrete `σ`-algebra on `WithDiv CoinVal`. -/
theorem measurable_vonNeumannRun : Measurable vonNeumannRun := by
  refine measurable_to_countable' fun z ↦ ?_
  rcases z with _ | (_ | _)
  · rw [vonNeumannRun_preimage_bot]
    exact MeasurableSet.iInter fun k ↦
      measurableSet_eq_fun (measurable_pi_apply (2 * k)) (measurable_pi_apply (2 * k + 1))
  · rw [vonNeumannRun_preimage_val_H]
    exact MeasurableSet.iUnion fun k ↦ (measurableSet_pair_eq_lt k).inter
      ((measurableSet_eq_fun (measurable_pi_apply (2 * k)) measurable_const).inter
        (measurableSet_eq_fun (measurable_pi_apply (2 * k + 1)) measurable_const))
  · rw [vonNeumannRun_preimage_val_T]
    exact MeasurableSet.iUnion fun k ↦ (measurableSet_pair_eq_lt k).inter
      ((measurableSet_eq_fun (measurable_pi_apply (2 * k)) measurable_const).inter
        (measurableSet_eq_fun (measurable_pi_apply (2 * k + 1)) measurable_const))

/-- Bundled measurable tape computation `vn : TapeM StreamTape CoinVal` implementing von Neumann's
unbiasing procedure. -/
noncomputable def vonNeumann : TapeM StreamTape CoinVal where
  run := vonNeumannRun
  measurable_run := by exact measurable_vonNeumannRun

/-- Pointwise evaluation of `vonNeumann` agrees with `vonNeumannRun`. -/
@[simp, grind =]
theorem vonNeumann_apply (r : StreamTape) : vonNeumann r = vonNeumannRun r := rfl

/-- Bitwise complement map `flip : StreamTape → StreamTape` defined by `flip(r)(n) = 1 - r(n)`. -/
def bitFlip (r : StreamTape) : StreamTape := fun n ↦ 1 - r n

/-- Coordinate evaluation of `bitFlip`. -/
@[simp, grind =]
theorem bitFlip_apply (r : StreamTape) (n : ℕ) : bitFlip r n = 1 - r n := rfl

private theorem one_sub_involutive_fin2 : Function.Involutive (fun b : Fin 2 ↦ 1 - b) := by
  intro b; fin_cases b <;> decide

private theorem one_sub_eq_iff_fin2 {a b : Fin 2} : 1 - a = 1 - b ↔ a = b :=
  one_sub_involutive_fin2.injective.eq_iff

/-- `bitFlip` is an involution on `StreamTape`. -/
theorem bitFlip_involutive : Function.Involutive bitFlip :=
  fun r ↦ funext fun n ↦ one_sub_involutive_fin2 (r n)

/-- Applying `bitFlip` twice returns the original stream. -/
@[simp, grind =]
theorem bitFlip_bitFlip (r : StreamTape) : bitFlip (bitFlip r) = r :=
  bitFlip_involutive r

/-- Measurability of `bitFlip : StreamTape → StreamTape`. -/
@[fun_prop]
theorem measurable_bitFlip : Measurable bitFlip :=
  Measurable.of_eval fun n ↦
    (Measurable.of_discrete : Measurable fun b : Fin 2 ↦ 1 - b).comp (measurable_pi_apply n)

/-- Outcome swap map `swap : WithDiv CoinVal → WithDiv CoinVal` exchanging `H` and `T` while
preserving `bot`. -/
def coinSwap : WithDiv CoinVal → WithDiv CoinVal
  | .bot => .bot
  | .val .H => .val .T
  | .val .T => .val .H

/-- `coinSwap` preserves divergence `bot`. -/
@[simp, grind =]
theorem coinSwap_bot : coinSwap .bot = .bot := rfl

/-- `coinSwap` maps `val H` to `val T`. -/
@[simp, grind =]
theorem coinSwap_val_H : coinSwap (.val .H) = .val .T := rfl

/-- `coinSwap` maps `val T` to `val H`. -/
@[simp, grind =]
theorem coinSwap_val_T : coinSwap (.val .T) = .val .H := rfl

/-- `coinSwap` is an involution on `WithDiv CoinVal`. -/
theorem coinSwap_involutive : Function.Involutive coinSwap := by
  rintro (_ | (_ | _)) <;> rfl

/-- Fundamental tape symmetry of von Neumann's procedure: flipping all bits on the input stream
swaps `H` and `T` outcomes while preserving divergence. -/
theorem vonNeumann_bitFlip (r : StreamTape) :
    vonNeumann (bitFlip r) = coinSwap (vonNeumann r) := by
  classical
  simp only [vonNeumann_apply, vonNeumannRun]
  have hiff : ∀ k : ℕ, (bitFlip r (2 * k) ≠ bitFlip r (2 * k + 1)) ↔ (r (2 * k) ≠ r (2 * k + 1)) :=
    fun k ↦ not_congr one_sub_eq_iff_fin2
  by_cases hex : ∃ k : ℕ, r (2 * k) ≠ r (2 * k + 1)
  · have hex' : ∃ k : ℕ, bitFlip r (2 * k) ≠ bitFlip r (2 * k + 1) :=
      let ⟨k, hk⟩ := hex; ⟨k, (hiff k).mpr hk⟩
    have hfind : Nat.find hex' = Nat.find hex :=
      (Nat.find_eq_iff hex').mpr
        ⟨(hiff _).mpr (Nat.find_spec hex), fun j hj h ↦ Nat.find_min hex hj ((hiff j).mp h)⟩
    rw [dite_eq_left hex', dite_eq_left hex, hfind, bitFlip_apply]
    by_cases h0 : r (2 * Nat.find hex) = 0
    · rw [ite_eq_left h0, ite_eq_right (by simp [h0]), coinSwap_val_H]
    · have h1 : r (2 * Nat.find hex) = 1 := fin2_eq_one_of_ne_zero h0
      rw [ite_eq_right h0, ite_eq_left (by simp [h1]), coinSwap_val_T]
  · have hex' : ¬ ∃ k : ℕ, bitFlip r (2 * k) ≠ bitFlip r (2 * k + 1) :=
      fun ⟨k, hk⟩ ↦ hex ⟨k, (hiff k).mp hk⟩
    rw [dite_eq_right hex', dite_eq_right hex, coinSwap_bot]

/-- Measurable crisp truth value `α_H ∈ Ω_meas` testing whether `vonNeumann` returns `H` on a
stream `r` (evaluating to `0` on `T` and on divergence). -/
noncomputable def vnAlphaH : OmegaMeas StreamTape :=
  tapeModalityMeas vonNeumann (crispPostMeas {.H})

/-- Measurable crisp truth value `α_T ∈ Ω_meas` testing whether `vonNeumann` returns `T` on a
stream `r` (evaluating to `0` on `H` and on divergence). -/
noncomputable def vnAlphaT : OmegaMeas StreamTape :=
  tapeModalityMeas vonNeumann (crispPostMeas {.T})

/-- Pointwise tape-symmetry identity `α_H(flip(r)) = α_T(r)` for von Neumann's truth values. -/
@[simp, grind =]
theorem vnAlphaH_bitFlip (r : StreamTape) :
    vnAlphaH (bitFlip r) = vnAlphaT r := by
  change tapeModalityMeas vonNeumann (crispPostMeas {.H}) (bitFlip r) =
    tapeModalityMeas vonNeumann (crispPostMeas {.T}) r
  simp only [tapeModalityMeas_apply, vonNeumann_bitFlip]
  rcases vonNeumann r with _ | (_ | _) <;> simp

/-- Pointwise tape-symmetry identity `α_T(flip(r)) = α_H(r)`. -/
@[simp, grind =]
theorem vnAlphaT_bitFlip (r : StreamTape) :
    vnAlphaT (bitFlip r) = vnAlphaH r := by
  simpa using (vnAlphaH_bitFlip (bitFlip r)).symm

/-- Reindexing `vnAlphaH` along `bitFlip` in `OmegaMeas StreamTape` yields `vnAlphaT`. -/
@[simp, grind =]
theorem reindexOmegaMeas_bitFlip_vnAlphaH :
    reindexOmegaMeas bitFlip measurable_bitFlip vnAlphaH = vnAlphaT :=
  OmegaMeas.ext (funext vnAlphaH_bitFlip)

/-- Reindexing `vnAlphaH` along `bitFlip` in `OmegaR StreamTape` yields `vnAlphaT`. -/
@[simp, grind =]
theorem reindexOmega_bitFlip_vnAlphaH :
    reindexOmega bitFlip (vnAlphaH : OmegaR StreamTape) = (vnAlphaT : OmegaR StreamTape) :=
  funext vnAlphaH_bitFlip

/-- Proof-relevant transport of evidenced entailments along a code translation `trFlip` realizing
`bitFlip`: any entailment `φ -[e]-> ψ` over `StreamTape` translates to an entailment between the
`bitFlip`-reindexed specifications witnessed by `trFlip e`. -/
theorem entails_efTape_of_realizesBitFlip {Code : Type v}
    {app : Code → Code → TapeM StreamTape Code} {trFlip : Code → Code}
    (htr : RealizesTapeMap bitFlip measurable_bitFlip app app trFlip)
    {φ ψ : Code → OmegaR StreamTape} {e : Code}
    (hent : (efTape app).Entails φ e ψ) :
    (efTape app).Entails (reindexPred bitFlip φ) (trFlip e) (reindexPred bitFlip ψ) :=
  entails_efTape_of_realizesTapeMap htr hent

private theorem map_one_sub_fairBitMeasure :
    Measure.map (fun b : Fin 2 ↦ 1 - b) fairBitMeasure = fairBitMeasure := by
  classical
  ext S hS
  rw [Measure.map_apply Measurable.of_discrete hS]
  have h0 : ((0 : Fin 2) ∈ (fun b : Fin 2 ↦ 1 - b) ⁻¹' S) ↔ (1 : Fin 2) ∈ S := Iff.rfl
  have h1 : ((1 : Fin 2) ∈ (fun b : Fin 2 ↦ 1 - b) ⁻¹' S) ↔ (0 : Fin 2) ∈ S := Iff.rfl
  simp only [fairBitMeasure, smul_apply, FunLike.coe_add, Pi.add_apply,
    Measure.dirac_apply' _ (DiscreteMeasurableSpace.forall_measurableSet _)]
  rw [Set.indicator_apply, Set.indicator_apply, Set.indicator_apply, Set.indicator_apply]
  simp only [Pi.one_apply, h0, h1, add_comm]

/-- `bitFlip` preserves the fair coin stream product measure `fairStreamMeasure`. -/
theorem map_bitFlip_fairStreamMeasure :
    Measure.map bitFlip fairStreamMeasure = fairStreamMeasure := by
  change (Measure.infinitePi (fun _ : ℕ ↦ fairBitMeasure)).map
      (fun (r : StreamTape) (n : ℕ) ↦ 1 - r n) =
    Measure.infinitePi (fun _ : ℕ ↦ fairBitMeasure)
  rw [Measure.infinitePi_map_pi (fun _ : ℕ ↦ fairBitMeasure) (fun _ ↦ Measurable.of_discrete)]
  simp_rw [map_one_sub_fairBitMeasure]

/-- `pushTapeMeasure bitFlip fairStreamMeasure` equals `fairStreamMeasure`. -/
@[simp, grind =]
theorem pushTapeMeasure_bitFlip_fairStreamMeasure :
    pushTapeMeasure bitFlip fairStreamMeasure = fairStreamMeasure :=
  map_bitFlip_fairStreamMeasure

/-- Expectation extraction under `fairStreamMeasure` is invariant under precomposition with
`bitFlip`. -/
theorem expectExtract_comp_bitFlip (β : OmegaMeas StreamTape) :
    expectExtract fairStreamMeasure (reindexOmegaMeas bitFlip measurable_bitFlip β) =
      expectExtract fairStreamMeasure β := by
  rw [expectExtract_reindexOmegaMeas measurable_bitFlip fairStreamMeasure β]
  congr 1
  exact pushTapeMeasure_bitFlip_fairStreamMeasure

/-- By `bitFlip`-invariance of `fairStreamMeasure` and the tape symmetry `flip^Ω(α_H) = α_T`,
the extracted expectations of `vnAlphaH` and `vnAlphaT` are equal. -/
theorem expectExtract_vnAlphaH_eq_vnAlphaT :
    expectExtract fairStreamMeasure vnAlphaH = expectExtract fairStreamMeasure vnAlphaT := by
  rw [← reindexOmegaMeas_bitFlip_vnAlphaH, expectExtract_comp_bitFlip]

/-! ### 3. Section 4.2: Stream splitting (`tapeSplitK`, `tapeSplit`) and product-measure laws -/

/-- Outcome pushforward law `law(m) := tapeLaw fairStreamMeasure m` on `WithDiv X` of a stream
tape computation `m : TapeM StreamTape X` under the fair coin product measure. -/
noncomputable abbrev streamLaw {X : Type u} (m : TapeM StreamTape X) : Measure (WithDiv X) :=
  tapeLaw fairStreamMeasure m

/-- General `k`-ary stream-splitting map `split_k : (ℕ → α) → (Fin k → ℕ → α)` sending an infinite
sequence `r` to `k` sub-streams `r_i(n) = r(k * n + i)`. -/
def streamSplitK {α : Type u} (k : ℕ) (r : ℕ → α) : Fin k → ℕ → α :=
  fun i n ↦ r (k * n + i.1)

/-- Coordinate evaluation of `streamSplitK`. -/
@[simp, grind =]
theorem streamSplitK_apply {α : Type u} (k : ℕ) (r : ℕ → α) (i : Fin k) (n : ℕ) :
    streamSplitK k r i n = r (k * n + i.1) := rfl

/-- Measurability of `streamSplitK k` for any measurable coordinate space `α`. -/
@[fun_prop]
theorem measurable_streamSplitK {α : Type u} [MeasurableSpace α] (k : ℕ) :
    Measurable (streamSplitK (α := α) k) :=
  Measurable.of_eval fun (i : Fin k) ↦
    Measurable.of_eval fun (n : ℕ) ↦ measurable_pi_apply (k * n + i.1)

/-- Euclidean index equivalence `Fin k × ℕ ≃ ℕ` sending `(i, n)` to `k * n + i` for `k ≠ 0`. -/
private def finProdNatEquiv (k : ℕ) [NeZero k] : Fin k × ℕ ≃ ℕ where
  toFun p := k * p.2 + p.1.1
  invFun m := (⟨m % k, Nat.mod_lt m (NeZero.pos k)⟩, m / k)
  left_inv := by
    rintro ⟨⟨i, hi⟩, n⟩
    ext <;> dsimp only
    · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
    · rw [Nat.mul_add_div (NeZero.pos k), Nat.div_eq_of_lt hi, add_zero]
  right_inv m := Nat.div_add_mod m k

/-- General `k`-ary i.i.d. product-measure splitting theorem: for any probability measure `ρ₀` on
a measurable space `α` and any `k ≠ 0`, pushing `Measure.infinitePi (fun _ : ℕ ↦ ρ₀)` forward
along `streamSplitK k` yields the `k`-fold product measure
`Measure.pi (fun _ : Fin k ↦ Measure.infinitePi (fun _ : ℕ ↦ ρ₀))`. -/
theorem map_streamSplitK_infinitePi {α : Type u} [MeasurableSpace α] (ρ₀ : Measure α)
    [IsProbabilityMeasure ρ₀] (k : ℕ) [NeZero k] :
    Measure.map (streamSplitK k) (Measure.infinitePi (fun _ : ℕ ↦ ρ₀)) =
      Measure.pi (fun _ : Fin k ↦ Measure.infinitePi (fun _ : ℕ ↦ ρ₀)) := by
  let e : Fin k × ℕ ≃ ℕ := finProdNatEquiv k
  let eMeas : (Fin k × ℕ → α) ≃ᵐ (ℕ → α) := MeasurableEquiv.piCongrLeft (fun _ : ℕ ↦ α) e
  have hcomp :
      (streamSplitK (α := α) k) =
        (MeasurableEquiv.curry (Fin k) ℕ α) ∘ eMeas.symm := by
    ext r i n
    change r (k * n + i.1) = (Equiv.piCongrLeft (fun _ : ℕ ↦ α) e).symm r (i, n)
    rw [Equiv.piCongrLeft_symm_apply]
    rfl
  rw [hcomp, ← Measure.map_map (MeasurableEquiv.curry (Fin k) ℕ α).measurable eMeas.symm.measurable]
  have hcongr :
      (Measure.infinitePi (fun _ : ℕ ↦ ρ₀)).map eMeas.symm =
        Measure.infinitePi (fun _ : Fin k × ℕ ↦ ρ₀) := by
    symm
    rw [← MeasurableEquiv.map_apply_eq_iff_map_symm_apply_eq]
    exact Measure.infinitePi_map_piCongrLeft (fun _ : ℕ ↦ ρ₀) e
  rw [hcongr, Measure.infinitePi_map_curry (fun (_ : Fin k) (_ : ℕ) ↦ ρ₀), Measure.infinitePi_eq_pi]

/-- `k`-ary stream-splitting map `split_k : StreamTape → (Fin k → StreamTape)` specialized to
binary stream tapes `StreamTape = ℕ → Fin 2`, defined by `split_k(r)_i(n) = r(k * n + i)`. -/
def tapeSplitK (k : ℕ) (r : StreamTape) : Fin k → StreamTape :=
  streamSplitK k r

/-- Coordinate evaluation of `tapeSplitK`. -/
@[simp, grind =]
theorem tapeSplitK_apply (k : ℕ) (r : StreamTape) (i : Fin k) (n : ℕ) :
    tapeSplitK k r i n = r (k * n + i.1) := rfl

/-- Measurability of `tapeSplitK k : StreamTape → (Fin k → StreamTape)`. -/
@[fun_prop]
theorem measurable_tapeSplitK (k : ℕ) : Measurable (tapeSplitK k) :=
  measurable_streamSplitK k

/-- For `k ≠ 0`, `tapeSplitK k` pushes `fairStreamMeasure` forward to the `k`-fold product measure
`Measure.pi (fun _ : Fin k ↦ fairStreamMeasure)`. -/
theorem map_tapeSplitK_fairStreamMeasure (k : ℕ) [NeZero k] :
    Measure.map (tapeSplitK k) fairStreamMeasure =
      Measure.pi (fun _ : Fin k ↦ fairStreamMeasure) :=
  map_streamSplitK_infinitePi fairBitMeasure k

/-- `pushTapeMeasure (tapeSplitK k) fairStreamMeasure` equals the `k`-fold product measure. -/
@[simp, grind =]
theorem pushTapeMeasure_tapeSplitK_fairStreamMeasure (k : ℕ) [NeZero k] :
    pushTapeMeasure (tapeSplitK k) fairStreamMeasure =
      Measure.pi (fun _ : Fin k ↦ fairStreamMeasure) :=
  map_tapeSplitK_fairStreamMeasure k

/-- Even-indexed sub-stream `r_even(n) := r(2 * n)` of a binary stream `r : StreamTape`. -/
def evenTape (r : StreamTape) : StreamTape := fun n ↦ r (2 * n)

/-- Odd-indexed sub-stream `r_odd(n) := r(2 * n + 1)` of a binary stream `r : StreamTape`. -/
def oddTape (r : StreamTape) : StreamTape := fun n ↦ r (2 * n + 1)

/-- Binary even/odd stream-splitting map `split(r) := (evenTape r, oddTape r)`. -/
def tapeSplit (r : StreamTape) : StreamTape × StreamTape := (evenTape r, oddTape r)

/-- Coordinate evaluation of `evenTape`. -/
@[simp, grind =]
theorem evenTape_apply (r : StreamTape) (n : ℕ) : evenTape r n = r (2 * n) := rfl

/-- Coordinate evaluation of `oddTape`. -/
@[simp, grind =]
theorem oddTape_apply (r : StreamTape) (n : ℕ) : oddTape r n = r (2 * n + 1) := rfl

/-- Pointwise evaluation of `tapeSplit`. -/
@[simp, grind =]
theorem tapeSplit_apply (r : StreamTape) : tapeSplit r = (evenTape r, oddTape r) := rfl

/-- Measurability of `evenTape : StreamTape → StreamTape`. -/
@[fun_prop]
theorem measurable_evenTape : Measurable evenTape :=
  Measurable.of_eval fun n ↦ measurable_pi_apply (2 * n)

/-- Measurability of `oddTape : StreamTape → StreamTape`. -/
@[fun_prop]
theorem measurable_oddTape : Measurable oddTape :=
  Measurable.of_eval fun n ↦ measurable_pi_apply (2 * n + 1)

/-- Measurability of `tapeSplit : StreamTape → StreamTape × StreamTape`. -/
@[fun_prop]
theorem measurable_tapeSplit : Measurable tapeSplit :=
  measurable_evenTape.prodMk measurable_oddTape

/-- `tapeSplit` factors as `tapeSplitK 2` followed by `MeasurableEquiv.finTwoArrow`. -/
theorem tapeSplit_eq_finTwoArrow_comp_tapeSplitK :
    tapeSplit = MeasurableEquiv.finTwoArrow ∘ tapeSplitK 2 := by
  ext r n <;> simp [tapeSplit, evenTape, oddTape, tapeSplitK, streamSplitK]

/-- Pushing `fairStreamMeasure` forward along `tapeSplit` yields the binary product measure
`fairStreamMeasure.prod fairStreamMeasure` on `StreamTape × StreamTape`. -/
theorem map_tapeSplit_fairStreamMeasure :
    Measure.map tapeSplit fairStreamMeasure = fairStreamMeasure.prod fairStreamMeasure := by
  rw [tapeSplit_eq_finTwoArrow_comp_tapeSplitK,
    ← Measure.map_map MeasurableEquiv.finTwoArrow.measurable (measurable_tapeSplitK 2),
    map_tapeSplitK_fairStreamMeasure 2]
  exact (measurePreserving_finTwoArrow fairStreamMeasure).map_eq

/-- `pushTapeMeasure tapeSplit fairStreamMeasure` equals
`fairStreamMeasure.prod fairStreamMeasure`. -/
@[simp, grind =]
theorem pushTapeMeasure_tapeSplit_fairStreamMeasure :
    pushTapeMeasure tapeSplit fairStreamMeasure = fairStreamMeasure.prod fairStreamMeasure :=
  map_tapeSplit_fairStreamMeasure

/-- `evenTape` has distribution `fairStreamMeasure` under `fairStreamMeasure`. -/
theorem map_evenTape_fairStreamMeasure :
    Measure.map evenTape fairStreamMeasure = fairStreamMeasure := by
  have heq : evenTape = Prod.fst ∘ tapeSplit := rfl
  rw [heq, ← Measure.map_map measurable_fst measurable_tapeSplit,
    map_tapeSplit_fairStreamMeasure, Measure.map_fst_prod, measure_univ, one_smul]

/-- `oddTape` has distribution `fairStreamMeasure` under `fairStreamMeasure`. -/
theorem map_oddTape_fairStreamMeasure :
    Measure.map oddTape fairStreamMeasure = fairStreamMeasure := by
  have heq : oddTape = Prod.snd ∘ tapeSplit := rfl
  rw [heq, ← Measure.map_map measurable_snd measurable_tapeSplit,
    map_tapeSplit_fairStreamMeasure, Measure.map_snd_prod, measure_univ, one_smul]

/-- Stochastic independence of `evenTape` and `oddTape` under `fairStreamMeasure`. -/
theorem indepFun_evenTape_oddTape :
    IndepFun evenTape oddTape fairStreamMeasure := by
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_evenTape.aemeasurable
    measurable_oddTape.aemeasurable]
  change Measure.map tapeSplit fairStreamMeasure =
    (Measure.map evenTape fairStreamMeasure).prod (Measure.map oddTape fairStreamMeasure)
  rw [map_tapeSplit_fairStreamMeasure, map_evenTape_fairStreamMeasure,
    map_oddTape_fairStreamMeasure]

/-! ### 4. Almost-sure termination and exact fairness (`1 / 2`) of von Neumann unbiasing -/

private theorem fairStreamMeasure_forall_pair_eq_lt (N : ℕ) :
    fairStreamMeasure {r : StreamTape | ∀ k < N, r (2 * k) = r (2 * k + 1)} =
      (1 / 2 : ℝ≥0∞) ^ N := by
  have hMeasEq : MeasurableSet {p : StreamTape × StreamTape | ∀ k < N, p.1 k = p.2 k} := by
    have heq :
        {p : StreamTape × StreamTape | ∀ k < N, p.1 k = p.2 k} =
          ⋂ k ∈ Finset.range N, {p : StreamTape × StreamTape | p.1 k = p.2 k} := by
      ext p; simp
    rw [heq]
    exact Finset.measurableSet_biInter _ fun k _ ↦
      measurableSet_eq_fun ((measurable_pi_apply k).comp measurable_fst)
        ((measurable_pi_apply k).comp measurable_snd)
  have hpre :
      {r : StreamTape | ∀ k < N, r (2 * k) = r (2 * k + 1)} =
        tapeSplit ⁻¹' {p : StreamTape × StreamTape | ∀ k < N, p.1 k = p.2 k} := rfl
  rw [hpre, ← Measure.map_apply measurable_tapeSplit hMeasEq,
    map_tapeSplit_fairStreamMeasure, Measure.prod_apply hMeasEq]
  have hsec : ∀ r₁ : StreamTape,
      fairStreamMeasure (Prod.mk r₁ ⁻¹' {p : StreamTape × StreamTape | ∀ k < N, p.1 k = p.2 k}) =
        (1 / 2 : ℝ≥0∞) ^ N := by
    intro r₁
    let w : List (Fin 2) := List.ofFn (fun i : Fin N ↦ r₁ i.1)
    have hcyl :
        Prod.mk r₁ ⁻¹' {p : StreamTape × StreamTape | ∀ k < N, p.1 k = p.2 k} =
          prefixCylinder w := by
      ext r₂
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, mem_prefixCylinder_iff, w, List.length_ofFn,
        List.getElem_ofFn]
      exact ⟨fun h i hi ↦ (h i hi).symm, fun h i hi ↦ (h i hi).symm⟩
    rw [hcyl, fairStreamMeasure_prefixCylinder]
    simp [w]
  simp_rw [hsec, lintegral_const, measure_univ, mul_one]

/-- Von Neumann's procedure terminates `fairStreamMeasure`-almost surely: the divergence event
`{r | vonNeumann r = .bot}` has measure `0`. -/
theorem fairStreamMeasure_vonNeumann_bot :
    fairStreamMeasure {r : StreamTape | vonNeumann r = .bot} = 0 := by
  refine nonpos_iff_eq_zero.mp ?_
  refine ge_of_tendsto' (x := Filter.atTop)
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 / 2) (by norm_num)) fun N ↦ ?_
  have hsub :
      {r : StreamTape | vonNeumann r = .bot} ⊆
        {r : StreamTape | ∀ k < N, r (2 * k) = r (2 * k + 1)} := by
    intro r hr k _
    have hmem : r ∈ vonNeumannRun ⁻¹' ({.bot} : Set (WithDiv CoinVal)) := hr
    rw [vonNeumannRun_preimage_bot, Set.mem_iInter] at hmem
    exact hmem k
  exact (measure_mono hsub).trans_eq (fairStreamMeasure_forall_pair_eq_lt N)

/-- Because `vonNeumann` terminates almost surely under `fairStreamMeasure`, the extracted
expectations of `vnAlphaH` and `vnAlphaT` sum to `1`. -/
theorem coe_expectExtract_vnAlphaH_add_vnAlphaT :
    ((expectExtract fairStreamMeasure vnAlphaH : unitInterval) : ℝ) +
      ((expectExtract fairStreamMeasure vnAlphaT : unitInterval) : ℝ) = 1 := by
  rw [vnAlphaH, vnAlphaT, coe_expectExtract_tapeModalityMeas_crispPost,
    coe_expectExtract_tapeModalityMeas_crispPost]
  have hdisj : Disjoint (WithDiv.val '' ({.H} : Set CoinVal))
      (WithDiv.val '' ({.T} : Set CoinVal)) := by simp [Set.image_singleton]
  have hunion :
      (WithDiv.val '' ({.H} : Set CoinVal)) ∪ (WithDiv.val '' ({.T} : Set CoinVal)) =
        Set.range (WithDiv.val : CoinVal → WithDiv CoinVal) := by
    ext z; rcases z with _ | (_ | _) <;> simp
  rw [← measureReal_union hdisj trivial, hunion]
  have hbot : (tapeLaw fairStreamMeasure vonNeumann).real {.bot} = 0 := by
    rw [tapeLaw_real_apply, Measure.real]
    change (fairStreamMeasure {r : StreamTape | vonNeumann r = .bot}).toReal = 0
    rw [fairStreamMeasure_vonNeumann_bot, ENNReal.toReal_zero]
  linarith [tapeLaw_real_range_val_add_bot fairStreamMeasure vonNeumann]

/-- Exact fairness of von Neumann's procedure for `H`: combining tape-symmetry equality with
almost-sure termination yields `E_μ(α_H) = 1 / 2`. -/
theorem coe_expectExtract_vnAlphaH :
    ((expectExtract fairStreamMeasure vnAlphaH : unitInterval) : ℝ) = 1 / 2 := by
  have heq :
      ((expectExtract fairStreamMeasure vnAlphaH : unitInterval) : ℝ) =
        ((expectExtract fairStreamMeasure vnAlphaT : unitInterval) : ℝ) :=
    congrArg Subtype.val expectExtract_vnAlphaH_eq_vnAlphaT
  linarith [coe_expectExtract_vnAlphaH_add_vnAlphaT]

/-- Exact fairness of von Neumann's procedure for `T`: `E_μ(α_T) = 1 / 2`. -/
theorem coe_expectExtract_vnAlphaT :
    ((expectExtract fairStreamMeasure vnAlphaT : unitInterval) : ℝ) = 1 / 2 := by
  have heq :
      ((expectExtract fairStreamMeasure vnAlphaH : unitInterval) : ℝ) =
        ((expectExtract fairStreamMeasure vnAlphaT : unitInterval) : ℝ) :=
    congrArg Subtype.val expectExtract_vnAlphaH_eq_vnAlphaT
  linarith [coe_expectExtract_vnAlphaH_add_vnAlphaT]

/-! ### 5. Split sequencing `splitBind`, law convolution, and multi-tape transport -/

/-- Strict extension of a Kleisli continuation `f : X → TapeM R Y` to divergence-extended inputs
`WithDiv X`, mapping `.bot` to `TapeM.bot` and `.val x` to `f x`. -/
def liftWithDivTapeM {R : Type u} [MeasurableSpace R] {X : Type v} {Y : Type w}
    (f : X → TapeM R Y) : WithDiv X → TapeM R Y
  | .bot => TapeM.bot
  | .val x => f x

/-- Evaluating `liftWithDivTapeM` on `bot` yields `TapeM.bot`. -/
@[simp, grind =]
theorem liftWithDivTapeM_bot {R : Type u} [MeasurableSpace R] {X : Type v} {Y : Type w}
    (f : X → TapeM R Y) :
    liftWithDivTapeM f (.bot : WithDiv X) = TapeM.bot := rfl

/-- Evaluating `liftWithDivTapeM` on `val x` yields `f x`. -/
@[simp, grind =]
theorem liftWithDivTapeM_val {R : Type u} [MeasurableSpace R] {X : Type v} {Y : Type w}
    (f : X → TapeM R Y) (x : X) :
    liftWithDivTapeM f (.val x) = f x := rfl

private theorem measurable_liftWithDiv_comp {Ω : Type*} [MeasurableSpace Ω]
    {X : Type u} {Y : Type v} [Countable X]
    {m₀ : Ω → WithDiv X} (hm₀ : Measurable m₀)
    {f₀ : X → Ω → WithDiv Y} (hf₀ : ∀ x : X, Measurable (f₀ x)) :
    Measurable (fun ω : Ω ↦ match m₀ ω with | .bot => WithDiv.bot | .val x => f₀ x ω) := by
  classical
  intro S _
  have hpre :
      (fun ω : Ω ↦ match m₀ ω with | .bot => WithDiv.bot | .val x => f₀ x ω) ⁻¹' S =
        (if (.bot : WithDiv Y) ∈ S then m₀ ⁻¹' {WithDiv.bot} else ∅) ∪
          ⋃ x : X, (m₀ ⁻¹' {.val x} ∩ (f₀ x) ⁻¹' S) := by
    ext ω
    change (match m₀ ω with | .bot => WithDiv.bot | .val x => f₀ x ω) ∈ S ↔ _
    rcases hmω : m₀ ω with _ | x
    · simp only [Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_singleton_iff]
      split_ifs with hb
      · exact ⟨fun _ ↦ Or.inl hmω, fun _ ↦ hb⟩
      · refine ⟨fun h ↦ (hb h).elim, ?_⟩
        rintro (h0 | ⟨x, hx, _⟩)
        · exact h0.elim
        · rw [hmω] at hx; cases hx
    · simp only [Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_singleton_iff]
      refine ⟨fun hfx ↦ Or.inr ⟨x, hmω, hfx⟩, ?_⟩
      rintro (h0 | ⟨x', hx', hfx'⟩)
      · split_ifs at h0
        · rw [Set.mem_preimage, Set.mem_singleton_iff, hmω] at h0; cases h0
        · exact h0.elim
      · rw [hmω, WithDiv.val.injEq] at hx'
        exact hx' ▸ hfx'
  rw [hpre]
  refine MeasurableSet.union ?_ (MeasurableSet.iUnion fun x ↦ ?_)
  · split_ifs
    · exact hm₀ (trivial : MeasurableSet ({.bot} : Set (WithDiv X)))
    · exact MeasurableSet.empty
  · exact (hm₀ (trivial : MeasurableSet ({.val x} : Set (WithDiv X)))).inter
      (hf₀ x (trivial : MeasurableSet S))

/-- Split sequential composition `m >>=_{split} f : TapeM StreamTape Y` over a countable
intermediate outcome type `[Countable X]`: splits the input stream into `(evenTape r, oddTape r)`,
runs `m` on `evenTape r`, and feeds `oddTape r` to `f x` upon convergence `m (evenTape r) = .val x`
(propagating `.bot` on divergence). -/
def splitBind {X : Type u} {Y : Type v} [Countable X]
    (m : TapeM StreamTape X) (f : X → TapeM StreamTape Y) : TapeM StreamTape Y where
  run r := match m (evenTape r) with
    | .bot => .bot
    | .val x => f x (oddTape r)
  measurable_run := by
    exact measurable_liftWithDiv_comp (m.measurable.comp measurable_evenTape)
      (fun x ↦ (f x).measurable.comp measurable_oddTape)

/-- Pointwise evaluation of `splitBind m f` in terms of `liftWithDivTapeM`, `evenTape`, and
`oddTape`. -/
@[simp, grind =]
theorem splitBind_apply {X : Type u} {Y : Type v} [Countable X]
    (m : TapeM StreamTape X) (f : X → TapeM StreamTape Y) (r : StreamTape) :
    splitBind m f r = liftWithDivTapeM f (m (evenTape r)) (oddTape r) := by
  change (match m (evenTape r) with | .bot => WithDiv.bot | .val x => f x (oddTape r)) = _
  rcases m (evenTape r) with _ | x <;> rfl

private theorem measurable_uncurry_splitBind {X : Type u} {Y : Type v} [Countable X]
    (m : TapeM StreamTape X) (f : X → TapeM StreamTape Y) :
    Measurable (fun p : StreamTape × StreamTape ↦ liftWithDivTapeM f (m p.1) p.2) := by
  have heq :
      (fun p : StreamTape × StreamTape ↦ liftWithDivTapeM f (m p.1) p.2) =
        fun p ↦ match m p.1 with | .bot => WithDiv.bot | .val x => f x p.2 := by
    ext ⟨r₁, r₂⟩
    rcases m r₁ with _ | x <;> rfl
  rw [heq]
  exact measurable_liftWithDiv_comp (m.measurable.comp measurable_fst)
    (fun x ↦ (f x).measurable.comp measurable_snd)

/-- Law of split sequential composition (`ℝ≥0∞` Lebesgue-integral form): for every outcome event
`B : Set (WithDiv Y)`, the outcome law of `splitBind m f` at `B` equals the integral of
`z ↦ streamLaw (liftWithDivTapeM f z) B` against `streamLaw m`. -/
theorem streamLaw_splitBind_apply {X : Type u} {Y : Type v} [Countable X]
    (m : TapeM StreamTape X) (f : X → TapeM StreamTape Y) (B : Set (WithDiv Y)) :
    streamLaw (splitBind m f) B =
      ∫⁻ z : WithDiv X, streamLaw (liftWithDivTapeM f z) B ∂(streamLaw m) := by
  let g : StreamTape × StreamTape → WithDiv Y :=
    fun p ↦ liftWithDivTapeM f (m p.1) p.2
  have hg : Measurable g := measurable_uncurry_splitBind m f
  have hS : MeasurableSet (g ⁻¹' B) := hg (trivial : MeasurableSet B)
  have hpre : (splitBind m f) ⁻¹' B = tapeSplit ⁻¹' (g ⁻¹' B) := by ext r; simp [g]
  rw [tapeLaw_apply, hpre, ← Measure.map_apply measurable_tapeSplit hS,
    map_tapeSplit_fairStreamMeasure, Measure.prod_apply hS]
  have hsec : ∀ r₁ : StreamTape,
      fairStreamMeasure (Prod.mk r₁ ⁻¹' (g ⁻¹' B)) =
        streamLaw (liftWithDivTapeM f (m r₁)) B := by
    intro r₁; rw [tapeLaw_apply]; rfl
  simp_rw [hsec]
  have hmap : streamLaw m = Measure.map m fairStreamMeasure :=
    Measure.ext fun A hA ↦ (tapeLaw_apply fairStreamMeasure m A).trans
      (Measure.map_apply m.measurable hA).symm
  rw [hmap, lintegral_map Measurable.of_discrete m.measurable]

/-- Law of split sequential composition (real Bochner-integral form): for every outcome event
`B : Set (WithDiv Y)`, `(streamLaw (splitBind m f)).real B` integrates
`z ↦ (streamLaw (liftWithDivTapeM f z)).real B` against `streamLaw m`. -/
theorem streamLaw_real_splitBind_apply {X : Type u} {Y : Type v} [Countable X]
    (m : TapeM StreamTape X) (f : X → TapeM StreamTape Y) (B : Set (WithDiv Y)) :
    (streamLaw (splitBind m f)).real B =
      ∫ z : WithDiv X, (streamLaw (liftWithDivTapeM f z)).real B ∂(streamLaw m) := by
  rw [Measure.real, streamLaw_splitBind_apply]
  have hlt : ∀ z : WithDiv X, streamLaw (liftWithDivTapeM f z) B < ⊤ :=
    fun z ↦ measure_lt_top (streamLaw (liftWithDivTapeM f z)) B
  rw [← integral_toReal Measurable.of_discrete.aemeasurable (Filter.Eventually.of_forall hlt)]
  rfl

/-- Countable-sum law formula for terminating events `WithDiv.val '' S`: because divergence `.bot`
contributes `0` to `WithDiv.val '' S`, `(streamLaw (splitBind m f)).real (WithDiv.val '' S)`
sums `(streamLaw (f x)).real (WithDiv.val '' S) * (streamLaw m).real {.val x}` over `x : X`. -/
theorem streamLaw_real_splitBind_image_val {X : Type u} {Y : Type v} [Countable X]
    (m : TapeM StreamTape X) (f : X → TapeM StreamTape Y) (S : Set Y) :
    (streamLaw (splitBind m f)).real (WithDiv.val '' S) =
      ∑' x : X,
        (streamLaw (f x)).real (WithDiv.val '' S) * (streamLaw m).real {.val x} := by
  let B : Set (WithDiv Y) := WithDiv.val '' S
  let h : WithDiv X → ℝ := fun z ↦ (streamLaw (liftWithDivTapeM f z)).real B
  have hh_int : Integrable h (streamLaw m) :=
    (integrable_const (1 : ℝ)).mono' Measurable.of_discrete.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]
        exact measureReal_le_one)
  rw [streamLaw_real_splitBind_apply, integral_countable hh_int]
  have hinj : Function.Injective (WithDiv.val : X → WithDiv X) := fun _ _ h ↦ WithDiv.val.inj h
  rw [← hinj.tsum_eq]
  · refine tsum_congr fun x ↦ ?_
    simp [h, B, smul_eq_mul, mul_comm]
  · intro z hz
    rcases z with _ | x
    · exfalso
      apply hz
      have hbot_empty : (TapeM.bot : TapeM StreamTape Y) ⁻¹' B = ∅ := by ext r; simp [B]
      simp [h, tapeLaw_real_apply, hbot_empty]
    · exact ⟨x, rfl⟩

/-- Separation between ordinary monadic `TapeM.bind` (reusing the same stream) and `splitBind`
(enforcing fresh independent randomness): reading coordinate `0` twice via `TapeM.bind` assigns
probability `0` to `(0, 1)`, whereas `splitBind` assigns probability `1 / 4`. -/
theorem exists_streamLaw_bind_ne_splitBind :
    ∃ (m : TapeM StreamTape (Fin 2)) (f : Fin 2 → TapeM StreamTape (Fin 2 × Fin 2)),
      streamLaw (m.bind f) {.val (0, 1)} = 0 ∧
      streamLaw (splitBind m f) {.val (0, 1)} = 1 / 4 ∧
      streamLaw (m.bind f) ≠ streamLaw (splitBind m f) := by
  let read0 : TapeM StreamTape (Fin 2) :=
    ⟨fun r ↦ .val (r 0), Measurable.of_discrete.comp (measurable_pi_apply (0 : ℕ))⟩
  let f : Fin 2 → TapeM StreamTape (Fin 2 × Fin 2) :=
    fun b ↦ read0.map (fun b' ↦ (b, b'))
  have h0 : streamLaw (read0.bind f) {.val (0, 1)} = 0 := by
    rw [tapeLaw_apply]
    have hempty : (read0.bind f) ⁻¹' ({.val (0, 1)} : Set (WithDiv (Fin 2 × Fin 2))) = ∅ := by
      ext r
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false,
        TapeM.bind_apply, read0, f, TapeM.map_apply, WithDiv.map_val, WithDiv.val.injEq,
        Prod.mk.injEq, not_and]
      intro hr0; rw [hr0]; decide
    rw [hempty, measure_empty]
  have h14 : streamLaw (splitBind read0 f) {.val (0, 1)} = 1 / 4 := by
    rw [tapeLaw_apply]
    have hcyl :
        (splitBind read0 f) ⁻¹' ({.val (0, 1)} : Set (WithDiv (Fin 2 × Fin 2))) =
          prefixCylinder [0, 1] := by
      ext r
      simp only [Set.mem_preimage, Set.mem_singleton_iff, splitBind_apply, read0,
        liftWithDivTapeM_val, f, TapeM.map_apply, evenTape_apply, Nat.mul_zero, oddTape_apply,
        zero_add, WithDiv.map_val, WithDiv.val.injEq, Prod.mk.injEq, mem_prefixCylinder_iff,
        List.length_cons, List.length_nil]
      refine ⟨fun ⟨hr0, hr1⟩ i hi ↦ ?_, fun hw ↦ ⟨hw 0 (by omega), hw 1 (by omega)⟩⟩
      interval_cases i <;> assumption
    rw [hcyl, fairStreamMeasure_prefixCylinder]
    change (1 / 2 : ℝ≥0∞) ^ 2 = 1 / 4
    rw [sq, one_div, one_div, ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  refine ⟨read0, f, h0, h14, fun heq ↦ ?_⟩
  have hval := congrArg (fun ν : Measure (WithDiv (Fin 2 × Fin 2)) ↦ ν {.val (0, 1)}) heq
  rw [h0, h14, one_div] at hval
  exact (ENNReal.inv_ne_zero.mpr (by norm_num)) hval.symm

/-- Two-tape-to-one-tape entailment transport along a realizable `tapeSplit` translation: any
evidenced entailment `φ' -[e]-> ψ'` proved over `StreamTape × StreamTape` transports to a
single-tape entailment `(reindexPred tapeSplit φ') -[trSplit e]-> (reindexPred tapeSplit ψ')`
whose extracted expectation semantics matches independent product sampling under
`fairStreamMeasure.prod fairStreamMeasure`. -/
theorem entails_efTape_of_realizesTapeSplit {Code : Type u}
    {app1 : Code → Code → TapeM StreamTape Code}
    {app2 : Code → Code → TapeM (StreamTape × StreamTape) Code}
    {trSplit : Code → Code}
    (htr : RealizesTapeMap tapeSplit measurable_tapeSplit app1 app2 trSplit)
    {φ' ψ' : Code → OmegaR (StreamTape × StreamTape)} {e : Code}
    (hent : (efTape app2).Entails φ' e ψ') :
    (efTape app1).Entails (reindexPred tapeSplit φ') (trSplit e) (reindexPred tapeSplit ψ') :=
  entails_efTape_of_realizesTapeMap htr hent

/-- Expectation extraction along `tapeSplit` identifies single-stream expectations of reindexed
two-tape observables with product-measure expectations over
`fairStreamMeasure.prod fairStreamMeasure`. -/
theorem expectExtract_reindexOmegaMeas_tapeSplit
    (α' : OmegaMeas (StreamTape × StreamTape)) :
    expectExtract fairStreamMeasure (reindexOmegaMeas tapeSplit measurable_tapeSplit α') =
      expectExtract (fairStreamMeasure.prod fairStreamMeasure) α' := by
  rw [expectExtract_reindexOmegaMeas measurable_tapeSplit fairStreamMeasure α']
  congr 1
  exact pushTapeMeasure_tapeSplit_fairStreamMeasure

/-- `k`-tape-to-one-tape entailment transport along a realizable `tapeSplitK k` translation. -/
theorem entails_efTape_of_realizesTapeSplitK {Code : Type u} (k : ℕ)
    {app1 : Code → Code → TapeM StreamTape Code}
    {appK : Code → Code → TapeM (Fin k → StreamTape) Code}
    {trK : Code → Code}
    (htr : RealizesTapeMap (tapeSplitK k) (measurable_tapeSplitK k) app1 appK trK)
    {φ' ψ' : Code → OmegaR (Fin k → StreamTape)} {e : Code}
    (hent : (efTape appK).Entails φ' e ψ') :
    (efTape app1).Entails
      (reindexPred (tapeSplitK k) φ') (trK e) (reindexPred (tapeSplitK k) ψ') :=
  entails_efTape_of_realizesTapeMap htr hent

/-- Expectation extraction along `tapeSplitK k` (`k ≠ 0`) identifies single-stream expectations of
reindexed `k`-tape observables with expectations under the `k`-fold product measure
`Measure.pi (fun _ : Fin k ↦ fairStreamMeasure)`. -/
theorem expectExtract_reindexOmegaMeas_tapeSplitK (k : ℕ) [NeZero k]
    (α' : OmegaMeas (Fin k → StreamTape)) :
    expectExtract fairStreamMeasure (reindexOmegaMeas (tapeSplitK k) (measurable_tapeSplitK k) α') =
      expectExtract (Measure.pi (fun _ : Fin k ↦ fairStreamMeasure)) α' := by
  rw [expectExtract_reindexOmegaMeas (measurable_tapeSplitK k) fairStreamMeasure α']
  congr 1
  exact pushTapeMeasure_tapeSplitK_fairStreamMeasure k

end Papers.arxiv_2605_07259

end
