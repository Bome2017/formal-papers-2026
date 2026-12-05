module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hadley Black, Geelon So, "Learning
   Nearest-Neighbor Maps from Adaptive Queries", arXiv:2608.07352,
   https://arxiv.org/abs/2608.07352. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07352.LowerBoundMeasurability
public import Mathlib.Analysis.InnerProductSpace.Basic

import Mathlib.MeasureTheory.Function.Floor

/-!
# One-Dimensional Sentinel-Block Lower Bound

This module proves the reusable 1D sentinel-block $\Omega(n)$ query-complexity lower bound used in
the small-probability regime of `WorstCaseLowerBound`, the additive ball lower bound of Theorem
`thm:lower-bound-nice-domains`, and the $d = 2$ case of the Euclidean cone lower bounds:

* `segment_lower_bound`: any measurable randomized adaptive algorithm that recovers every
  $n$-point hidden set ($n \ge 2$) in a domain containing a line segment (with a measurable
  coordinate projection preserving relative distances along the segment) with probability
  $p \in (0, 1]$ must make at least $n / 4$ queries.
* `segment_lower_bound_inner`: specialization to any inner-product space and any domain containing
  a line segment, using orthogonal projection onto the segment direction.
-/

public section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2608_07352

section SegmentLowerBound

/-- Every single-query simulator step adds at most one block index to `simHitSet`. -/
private theorem simHitSet_card_le {Q Ans Out α : Type*} {k : ℕ}
    (alg : AdaptiveQueryAlg Q Ans Out) (baseOracle : Q → Ans)
    (blockOf : Q → Option (Fin k)) (Hits : Fin k → Q → α → Prop)
    [∀ i q a, Decidable (Hits i q a)] (hitAns : Fin k → α → Ans)
    (u : Fin k → α) :
    ∀ (m : ℕ) (st : SimState Q Ans),
      (simHitSet alg baseOracle blockOf Hits hitAns u m st).card ≤ m := by
  intro m
  induction m with
  | zero =>
    intro st
    simp [simHitSet_zero]
  | succ m ih =>
    intro st
    rw [simHitSet_succ]
    cases nextQuery alg st with
    | none => simp
    | some q =>
      dsimp only
      set rest := simHitSet alg baseOracle blockOf Hits hitAns u m
        (applyAnswer alg st (blockOracle baseOracle blockOf Hits hitAns u q))
      have hrest : rest.card ≤ m := ih _
      cases blockOf q with
      | none =>
        dsimp only
        omega
      | some i =>
        dsimp only
        split_ifs
        · exact (Finset.card_insert_le i rest).trans (Nat.add_le_add_right hrest 1)
        · omega

/-- Uncurrying a family of measurable maps indexed by a countable discrete space is measurable. -/
private theorem measurable_uncurry_discrete {Θ Q E : Type*} [Countable Θ]
    [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ] [MeasurableSpace Q] [MeasurableSpace E]
    {o : Θ → Q → E} (ho : ∀ θ, Measurable (o θ)) : Measurable (Function.uncurry o) := by
  intro s hs
  have heq : Function.uncurry o ⁻¹' s = ⋃ θ : Θ, ({θ} : Set Θ) ×ˢ (o θ ⁻¹' s) := by
    ext ⟨θ, q⟩
    simp
  rw [heq]
  exact MeasurableSet.iUnion fun θ ↦ MeasurableSet.of_discrete.prod (ho θ hs)

/-- **1D Sentinel-Block $\Omega(n)$ Lower Bound**:
Suppose a domain `K ⊆ E` contains a line segment `{c + t • e | t ∈ [0, L]}` (`L > 0`, `e ≠ 0`),
and admits a measurable coordinate map `coord : K → ℝ` such that distances from any query `q : K`
to points on the segment are ordered identically to `|coord q - s|`. Then for any `n ≥ 2` and
`p > 0`, any measurable randomized adaptive algorithm recovering every `n`-point hidden set
`H ⊆ K` with probability at least `p` in `M` queries satisfies `(n : ℝ) / 4 ≤ M`. -/
theorem segment_lower_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E} {c e : E} {L : ℝ} (he : e ≠ 0) (hL : 0 < L)
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) L, c + t • e ∈ K)
    (coord : K → ℝ) (hcoord_meas : Measurable coord)
    (hcoord_dist : ∀ (q : K) {s₁ s₂ : ℝ},
      s₁ ∈ Set.Icc (0 : ℝ) L → s₂ ∈ Set.Icc (0 : ℝ) L →
      (‖(q : E) - (c + s₁ • e)‖ ≤ ‖(q : E) - (c + s₂ • e)‖ ↔ |coord q - s₁| ≤ |coord q - s₂|))
    {p : ℝ} (hp : 0 < p) {n : ℕ} (hn : 2 ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] (R : RandomizedQueryAlg Ω K E (FinSeq E)) (M : ℕ)
    (hR : R.IsMeasurable)
    (hrec : ∀ (H : Set E) (o : K → E), H ⊆ K → H.Finite → H.ncard = n →
      IsNearestNeighborMap K H o →
      R.QueryBound o M ∧
      ENNReal.ofReal p ≤ R.prob {ω | ∃ out : FinSeq E,
        (R.alg ω).Outputs o out ∧ out.toSet = H}) :
    (n : ℝ) / 4 ≤ (M : ℝ) := by
  classical
  have _ : IsProbabilityMeasure R.prob := R.isProbabilityMeasure
  have hpt_inj : Function.Injective (fun t : ℝ ↦ c + t • e) := fun t₁ t₂ h ↦ by
    have h1 : t₁ • e = t₂ • e := add_left_cancel h
    exact smul_left_injective ℝ he h1
  by_cases hn2 : n = 2
  · -- Case `n = 2`: show `1 ≤ M` (so `2 / 4 ≤ 1 ≤ M`).
    subst hn2
    suffices h1 : 1 ≤ M by
      have h1R : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast h1
      linarith
    by_contra hM0
    have hMz : M = 0 := by omega
    subst hMz
    let B : ℕ := Nat.ceil (1 / p) + 1
    have hBpos : 0 < B := Nat.succ_pos _
    have hBp : (1 : ℝ) / (B : ℝ) < p := by
      have hBgt : 1 / p < (B : ℝ) := by
        have hceil : 1 / p ≤ (Nat.ceil (1 / p) : ℝ) := Nat.le_ceil _
        have : (B : ℝ) = (Nat.ceil (1 / p) : ℝ) + 1 := by simp [B]
        linarith
      exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (B : ℝ))).mpr
        (by rwa [div_lt_iff₀ hp, mul_comm] at hBgt)
    let _ : MeasurableSpace (Fin B) := ⊤
    have _ : DiscreteMeasurableSpace (Fin B) := ⟨fun _ ↦ trivial⟩
    let ν : Measure (Fin B) := ((B : ℝ≥0∞)⁻¹) • Measure.count
    have _ : IsProbabilityMeasure ν := by
      refine ⟨?_⟩
      simp only [ν, smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
        Fintype.card_fin, ENat.toENNReal_coe]
      exact ENNReal.inv_mul_cancel (by exact_mod_cast hBpos.ne') (ENNReal.natCast_ne_top _)
    let sOf : Fin B → ℝ := fun a ↦ ((a.val : ℝ) + 1) / ((B : ℝ) + 1) * L
    have hsOf_mem : ∀ a : Fin B, sOf a ∈ Set.Icc (0 : ℝ) L := fun a ↦ by
      have ha1 : (0 : ℝ) < (a.val : ℝ) + 1 := by positivity
      have ha2 : (a.val : ℝ) + 1 < (B : ℝ) + 1 := by
        have : (a.val : ℝ) < (B : ℝ) := by exact_mod_cast a.isLt
        linarith
      have hfrac_le : ((a.val : ℝ) + 1) / ((B : ℝ) + 1) ≤ 1 :=
        (div_le_one (by positivity)).mpr ha2.le
      refine ⟨by positivity, ?_⟩
      nlinarith
    have hsOf_pos : ∀ a : Fin B, 0 < sOf a := fun a ↦ by
      have : (0 : ℝ) < (a.val : ℝ) + 1 := by positivity
      have : (0 : ℝ) < (B : ℝ) + 1 := by positivity
      positivity
    have hsOf_inj : Function.Injective sOf := fun a b h ↦ by
      have h1 : ((a.val : ℝ) + 1) / ((B : ℝ) + 1) = ((b.val : ℝ) + 1) / ((B : ℝ) + 1) :=
        mul_right_cancel₀ hL.ne' h
      have h2 : (a.val : ℝ) + 1 = (b.val : ℝ) + 1 :=
        (div_left_inj₀ (by positivity : ((B : ℝ) + 1) ≠ 0)).mp h1
      exact Fin.ext (by exact_mod_cast (by linarith : (a.val : ℝ) = (b.val : ℝ)))
    let Hseq : Fin B → FinSeq E := fun a ↦
      ⟨2, ![c + (0 : ℝ) • e, c + sOf a • e]⟩
    have hH_card : ∀ a : Fin B, (Hseq a).toSet.ncard = 2 := fun a ↦ by
      have hne : c + (0 : ℝ) • e ≠ c + sOf a • e := fun h ↦ (hsOf_pos a).ne (hpt_inj h)
      have heq : (Hseq a).toSet = {c + (0 : ℝ) • e, c + sOf a • e} := by
        ext x
        simp only [Hseq, FinSeq.mem_toSet_iff, mem_insert_iff, mem_singleton_iff]
        constructor
        · rintro ⟨i, rfl⟩; fin_cases i <;> simp
        · rintro (rfl | rfl)
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
      rw [heq, Set.ncard_pair hne]
    let o : Fin B → K → E := fun a q ↦
      if |coord q - 0| ≤ |coord q - sOf a| then c + (0 : ℝ) • e else c + sOf a • e
    have ho_nn : ∀ a : Fin B, IsNearestNeighborMap K (Hseq a).toSet (o a) := fun a ↦ by
      refine isNearestNeighborMap_iff_norm.mpr fun q ↦ ?_
      have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) L := ⟨le_rfl, hL.le⟩
      by_cases hcmp : |coord q - 0| ≤ |coord q - sOf a|
      · have hoq : o a q = c + (0 : ℝ) • e := by simp only [o, hcmp, ↓reduceIte]
        rw [hoq]
        refine ⟨FinSeq.mem_toSet_iff.mpr ⟨0, rfl⟩, fun h hh ↦ ?_⟩
        rcases FinSeq.mem_toSet_iff.mp hh with ⟨i, rfl⟩
        fin_cases i
        · exact le_rfl
        · exact (hcoord_dist q h0mem (hsOf_mem a)).mpr hcmp
      · have hoq : o a q = c + sOf a • e := by simp only [o, hcmp, ↓reduceIte]
        rw [hoq]
        refine ⟨FinSeq.mem_toSet_iff.mpr ⟨1, rfl⟩, fun h hh ↦ ?_⟩
        rcases FinSeq.mem_toSet_iff.mp hh with ⟨i, rfl⟩
        fin_cases i
        · have hle : |coord q - sOf a| ≤ |coord q - 0| := le_of_not_ge hcmp
          exact (hcoord_dist q (hsOf_mem a) h0mem).mpr hle
        · exact le_rfl
    have ho_meas : Measurable (Function.uncurry o) := by
      refine measurable_uncurry_discrete fun a ↦ ?_
      have hset : MeasurableSet {q : K | |coord q - 0| ≤ |coord q - sOf a|} :=
        measurableSet_le (continuous_abs.measurable.comp (hcoord_meas.sub measurable_const))
          (continuous_abs.measurable.comp (hcoord_meas.sub measurable_const))
      exact Measurable.ite hset measurable_const measurable_const
    have hrec_a : ∀ a : Fin B, R.QueryBound (o a) 0 ∧
        ENNReal.ofReal p ≤ R.prob {ω | ∃ out : FinSeq E,
          (R.alg ω).Outputs (o a) out ∧ out.toSet = (Hseq a).toSet} := fun a ↦ by
      refine hrec (Hseq a).toSet (o a) ?_ (Hseq a).toSet_finite (hH_card a) (ho_nn a)
      intro x hx
      rcases FinSeq.mem_toSet_iff.mp hx with ⟨i, rfl⟩
      fin_cases i
      · exact hseg 0 ⟨le_rfl, hL.le⟩
      · exact hseg (sOf a) (hsOf_mem a)
    let S : Set (Ω × Fin B) := {x | ∃ out : FinSeq E,
      (R.alg x.1).Outputs (o x.2) out ∧ out.toSet = (Hseq x.2).toSet}
    have hS_meas : MeasurableSet S :=
      measurableSet_recovery_param R hR ho_meas measurable_from_top (fun a ↦ (hrec_a a).1)
    have hdet : ∀ ω : Ω, ν {a : Fin B | (ω, a) ∈ S} ≤ ENNReal.ofReal ((1 : ℝ) / (B : ℝ)) := by
      intro ω
      set outOpt := match (R.alg ω).step FinSeq.empty with
        | .inl out => some out
        | .inr _ => (none : Option (FinSeq E))
      have hrun0 : ∀ a : Fin B, ((R.alg ω).run (o a) 0).2.2 = outOpt := fun a ↦ by
        rw [AdaptiveQueryAlg.run_zero]
        dsimp only [outOpt]
        cases (R.alg ω).step FinSeq.empty <;> rfl
      cases houtOpt : outOpt with
      | none =>
        have hemp : {a : Fin B | (ω, a) ∈ S} = ∅ := by
          ext a
          simp only [mem_ofPred_eq, S, mem_empty_iff_false, iff_false]
          rintro ⟨out, hout, _⟩
          have hqb := (RandomizedQueryAlg.queryBound_iff.mp (hrec_a a).1) ω
          have h1 := (AdaptiveQueryAlg.outputs_iff_run_eq_some_of_queryBound hqb).mp hout
          rw [hrun0 a, houtOpt] at h1
          simp at h1
        rw [hemp, measure_empty]
        exact zero_le
      | some out =>
        have hsubsing : {a : Fin B | (ω, a) ∈ S}.Subsingleton := by
          intro a₁ ha₁ a₂ ha₂
          obtain ⟨out₁, hout₁, hset₁⟩ := ha₁
          obtain ⟨out₂, hout₂, hset₂⟩ := ha₂
          have hqb₁ := (RandomizedQueryAlg.queryBound_iff.mp (hrec_a a₁).1) ω
          have hqb₂ := (RandomizedQueryAlg.queryBound_iff.mp (hrec_a a₂).1) ω
          have h1 := (AdaptiveQueryAlg.outputs_iff_run_eq_some_of_queryBound hqb₁).mp hout₁
          have h2 := (AdaptiveQueryAlg.outputs_iff_run_eq_some_of_queryBound hqb₂).mp hout₂
          rw [hrun0 a₁, houtOpt] at h1
          rw [hrun0 a₂, houtOpt] at h2
          have heq_set : (Hseq a₁).toSet = (Hseq a₂).toSet := by
            rw [← hset₁, ← hset₂, ← Option.some.inj h1, ← Option.some.inj h2]
          have hmem : c + sOf a₁ • e ∈ (Hseq a₂).toSet := by
            rw [← heq_set]
            exact FinSeq.mem_toSet_iff.mpr ⟨1, rfl⟩
          rcases FinSeq.mem_toSet_iff.mp hmem with ⟨i, hi⟩
          fin_cases i
          · exact ((hsOf_pos a₁).ne (hpt_inj hi)).elim
          · exact hsOf_inj (hpt_inj hi.symm)
        rcases hsubsing.eq_empty_or_singleton with hemp | ⟨a₀, ha₀⟩
        · rw [hemp, measure_empty]; exact zero_le
        · rw [ha₀]
          simp only [ν, smul_apply, smul_eq_mul]
          rw [Measure.count_singleton' MeasurableSet.of_discrete, mul_one]
          rw [ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < (B : ℝ)), ENNReal.ofReal_one,
            ENNReal.ofReal_natCast, one_div]
    have hyao := yao_lower_bound (P := R.prob) (μ := ν) hS_meas (fun a ↦ (hrec_a a).2) hdet
    have hp_le := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hyao
    linarith
  · -- Case `n ≥ 3`: let `k = (n - 1) / 2 ≥ 1`, `mSent = n - k ≥ k + 1`; show `k ≤ M`.
    have hn3 : 3 ≤ n := by omega
    let k : ℕ := (n - 1) / 2
    have hkpos : 1 ≤ k := by omega
    have h4k : n ≤ 4 * k := by omega
    suffices hkM : k ≤ M by
      have hkMR : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast hkM
      have h4kR : (n : ℝ) ≤ 4 * (k : ℝ) := by exact_mod_cast h4k
      linarith
    by_contra hMlt
    push Not at hMlt
    let mSent : ℕ := n - k
    have hmSent_ge : k + 1 ≤ mSent := by omega
    have hmSent2 : 2 ≤ mSent := by omega
    let Δ : ℝ := L / ((mSent - 1 : ℕ) : ℝ)
    have hΔpos : 0 < Δ := by
      have hm1 : (0 : ℝ) < ((mSent - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < mSent - 1)
      exact div_pos hL hm1
    have hmSent_Δ : ((mSent - 1 : ℕ) : ℝ) * Δ = L := by
      have hm1 : ((mSent - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : mSent - 1 ≠ 0)
      exact mul_div_cancel₀ L hm1
    let B : ℕ := Nat.ceil ((k : ℝ) / p) + 1
    have hBpos : 0 < B := Nat.succ_pos _
    have hkBp : (k : ℝ) / (B : ℝ) < p := by
      have hBgt : (k : ℝ) / p < (B : ℝ) := by
        have hceil : (k : ℝ) / p ≤ (Nat.ceil ((k : ℝ) / p) : ℝ) := Nat.le_ceil _
        have : (B : ℝ) = (Nat.ceil ((k : ℝ) / p) : ℝ) + 1 := by simp [B]
        linarith
      exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (B : ℝ))).mpr
        (by rwa [div_lt_iff₀ hp, mul_comm] at hBgt)
    let _ : MeasurableSpace (Fin B) := ⊤
    have _ : DiscreteMeasurableSpace (Fin B) := ⟨fun _ ↦ trivial⟩
    let ν : Measure (Fin B) := ((B : ℝ≥0∞)⁻¹) • Measure.count
    have _ : IsProbabilityMeasure ν := by
      refine ⟨?_⟩
      simp only [ν, smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
        Fintype.card_fin, ENat.toENNReal_coe]
      exact ENNReal.inv_mul_cancel (by exact_mod_cast hBpos.ne') (ENNReal.natCast_ne_top _)
    let sentCoord : Fin mSent → ℝ := fun r ↦ (r.val : ℝ) * Δ
    let sentPt : Fin mSent → E := fun r ↦ c + sentCoord r • e
    have hsent_mem : ∀ r : Fin mSent, sentCoord r ∈ Set.Icc (0 : ℝ) L := fun r ↦ by
      refine ⟨by positivity, ?_⟩
      have hr : (r.val : ℝ) ≤ ((mSent - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : r.val ≤ mSent - 1)
      calc
        (r.val : ℝ) * Δ ≤ ((mSent - 1 : ℕ) : ℝ) * Δ := mul_le_mul_of_nonneg_right hr hΔpos.le
        _ = L := hmSent_Δ
    let hidCoord : Fin k → Fin B → ℝ := fun i a ↦
      ((i.val : ℝ) + ((a.val : ℝ) + 1) / ((B : ℝ) + 1)) * Δ
    let hidPt : Fin k → Fin B → E := fun i a ↦ c + hidCoord i a • e
    have hhid_bounds : ∀ (i : Fin k) (a : Fin B),
        (i.val : ℝ) * Δ < hidCoord i a ∧ hidCoord i a < ((i.val : ℝ) + 1) * Δ := fun i a ↦ by
      have ha1 : (0 : ℝ) < ((a.val : ℝ) + 1) / ((B : ℝ) + 1) := by positivity
      have ha2 : ((a.val : ℝ) + 1) / ((B : ℝ) + 1) < 1 := by
        rw [div_lt_one (by positivity : (0 : ℝ) < (B : ℝ) + 1)]
        have : (a.val : ℝ) < (B : ℝ) := by exact_mod_cast a.isLt
        linarith
      constructor <;> dsimp only [hidCoord] <;> nlinarith
    have hhid_mem : ∀ (i : Fin k) (a : Fin B), hidCoord i a ∈ Set.Icc (0 : ℝ) L := fun i a ↦ by
      obtain ⟨hlo, hhi⟩ := hhid_bounds i a
      have hi_le : ((i.val : ℝ) + 1) ≤ ((mSent - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : i.val + 1 ≤ mSent - 1)
      refine ⟨by nlinarith [show (0 : ℝ) ≤ (i.val : ℝ) * Δ by positivity], ?_⟩
      calc
        hidCoord i a ≤ ((i.val : ℝ) + 1) * Δ := hhi.le
        _ ≤ ((mSent - 1 : ℕ) : ℝ) * Δ := mul_le_mul_of_nonneg_right hi_le hΔpos.le
        _ = L := hmSent_Δ
    have hhid_inj : ∀ i : Fin k, Function.Injective (hidPt i) := fun i a b h ↦ by
      have hc := hpt_inj h
      have h1 : (i.val : ℝ) + ((a.val : ℝ) + 1) / ((B : ℝ) + 1) =
          (i.val : ℝ) + ((b.val : ℝ) + 1) / ((B : ℝ) + 1) := mul_right_cancel₀ hΔpos.ne' hc
      have h2 : (a.val : ℝ) + 1 = (b.val : ℝ) + 1 :=
        (div_left_inj₀ (by positivity : ((B : ℝ) + 1) ≠ 0)).mp (add_left_cancel h1)
      exact Fin.ext (by exact_mod_cast (by linarith : (a.val : ℝ) = (b.val : ℝ)))
    let Hseq : (Fin k → Fin B) → FinSeq E := fun u ↦
      FinSeq.append ⟨mSent, sentPt⟩ ⟨k, fun i ↦ hidPt i (u i)⟩
    have hH_toSet : ∀ u : Fin k → Fin B,
        (Hseq u).toSet = Set.range sentPt ∪ Set.range (fun i : Fin k ↦ hidPt i (u i)) := fun u ↦ by
      ext x
      rw [show (Hseq u).toSet = (FinSeq.append ⟨mSent, sentPt⟩ ⟨k, fun i ↦ hidPt i (u i)⟩).toSet
        from rfl, FinSeq.mem_toSet_append]
      simp only [FinSeq.mem_toSet_iff, mem_union, mem_range]
    have hH_card : ∀ u : Fin k → Fin B, (Hseq u).toSet.ncard = n := fun u ↦ by
      have hinj_s : Function.Injective sentPt := fun r₁ r₂ h ↦ by
        have h1 := mul_right_cancel₀ hΔpos.ne' (hpt_inj h)
        exact Fin.ext (by exact_mod_cast h1)
      have hinj_h : Function.Injective (fun i : Fin k ↦ hidPt i (u i)) := fun i₁ i₂ h ↦ by
        have hc := hpt_inj h
        obtain ⟨hlo₁, hhi₁⟩ := hhid_bounds i₁ (u i₁)
        obtain ⟨hlo₂, hhi₂⟩ := hhid_bounds i₂ (u i₂)
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · have hle : ((i₁.val : ℝ) + 1) ≤ (i₂.val : ℝ) := by exact_mod_cast hlt
          nlinarith
        · have hle : ((i₂.val : ℝ) + 1) ≤ (i₁.val : ℝ) := by exact_mod_cast hgt
          nlinarith
      have hdisj : Disjoint (Set.range sentPt) (Set.range fun i : Fin k ↦ hidPt i (u i)) := by
        rw [Set.disjoint_left]
        rintro _ ⟨r, rfl⟩ ⟨i, hi⟩
        have hc := hpt_inj hi.symm
        obtain ⟨hlo, hhi⟩ := hhid_bounds i (u i)
        rcases le_or_gt r.val i.val with hle | hgt
        · have hleR : (r.val : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast hle
          dsimp only [sentCoord] at hc; nlinarith
        · have hgeR : ((i.val : ℝ) + 1) ≤ (r.val : ℝ) := by exact_mod_cast hgt
          dsimp only [sentCoord] at hc; nlinarith
      rw [hH_toSet, Set.ncard_union_eq hdisj (Set.finite_range _) (Set.finite_range _),
        Set.ncard_range_of_injective hinj_s, Set.ncard_range_of_injective hinj_h,
        Nat.card_fin, Nat.card_fin]
      omega
    -- Nearest sentinel index `baseIdx q : Fin mSent` minimizing `|coord q - r * Δ|`.
    let baseIdxOfInt : ℤ → Fin mSent := fun z ↦ ⟨min (mSent - 1) z.toNat, by omega⟩
    let baseIdx : K → Fin mSent := fun q ↦ baseIdxOfInt ⌊coord q / Δ + 1 / 2⌋
    let baseOracle : K → E := fun q ↦ sentPt (baseIdx q)
    have hbase_min : ∀ (q : K) (r : Fin mSent),
        |coord q - sentCoord (baseIdx q)| ≤ |coord q - sentCoord r| := by
      intro q r
      set t := coord q / Δ
      have ht : coord q = t * Δ := (div_mul_cancel₀ (coord q) hΔpos.ne').symm
      have habs : ∀ x : ℝ, |coord q - x * Δ| = |t - x| * Δ := fun x ↦ by
        rw [ht, ← sub_mul, abs_mul, abs_of_pos hΔpos]
      change |coord q - ((baseIdx q).val : ℝ) * Δ| ≤ |coord q - (r.val : ℝ) * Δ|
      rw [habs, habs]
      refine mul_le_mul_of_nonneg_right ?_ hΔpos.le
      set z : ℤ := ⌊t + 1 / 2⌋
      have hz1 : (z : ℝ) ≤ t + 1 / 2 := Int.floor_le (t + 1 / 2)
      have hz2 : t + 1 / 2 < (z : ℝ) + 1 := Int.lt_floor_add_one (t + 1 / 2)
      have hbval : (baseIdx q).val = min (mSent - 1) z.toNat := rfl
      rw [hbval]
      by_cases hzn : z ≤ 0
      · have hto0 : z.toNat = 0 := Int.toNat_of_nonpos hzn
        rw [hto0, Nat.min_zero]
        have hzR : (z : ℝ) ≤ 0 := by exact_mod_cast hzn
        have ht_lt : t < 1 / 2 := by linarith
        rcases Nat.eq_zero_or_pos r.val with hr0 | hrpos
        · simp [hr0]
        · have hr1 : (1 : ℝ) ≤ (r.val : ℝ) := by exact_mod_cast hrpos
          have h1 : |t - (r.val : ℝ)| = (r.val : ℝ) - t := by
            rw [abs_of_nonpos (by linarith)]; ring
          rw [h1, Nat.cast_zero, sub_zero, abs_le]
          constructor <;> linarith
      · push Not at hzn
        have htoz : (z.toNat : ℝ) = (z : ℝ) := by
          have : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hzn.le
          exact_mod_cast this
        by_cases hzbig : mSent - 1 ≤ z.toNat
        · rw [Nat.min_eq_left hzbig]
          have hzge : ((mSent - 1 : ℕ) : ℝ) ≤ (z : ℝ) := by
            rw [← htoz]; exact_mod_cast hzbig
          have hrle : (r.val : ℝ) ≤ ((mSent - 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : r.val ≤ mSent - 1)
          by_cases hreq : r.val = mSent - 1
          · simp [hreq]
          · have hrlt : (r.val : ℝ) + 1 ≤ ((mSent - 1 : ℕ) : ℝ) := by
              exact_mod_cast (by omega : r.val + 1 ≤ mSent - 1)
            have h1 : |t - (r.val : ℝ)| = t - (r.val : ℝ) := abs_of_nonneg (by linarith)
            rw [h1, abs_le]
            constructor <;> linarith
        · push Not at hzbig
          rw [Nat.min_eq_right hzbig.le, htoz]
          have hclose : |t - (z : ℝ)| ≤ 1 / 2 := by
            rw [abs_le]; constructor <;> linarith
          by_cases hrz : (r.val : ℝ) = (z : ℝ)
          · simp [hrz]
          · have hneZ : (r.val : ℤ) ≠ z := fun h ↦ hrz (by exact_mod_cast h)
            have hgap : (1 : ℝ) ≤ |(r.val : ℝ) - (z : ℝ)| := by
              rcases lt_or_gt_of_ne hneZ with hlt | hgt
              · have : (r.val : ℝ) + 1 ≤ (z : ℝ) := by exact_mod_cast hlt
                rw [abs_of_neg (by linarith)]; linarith
              · have : (z : ℝ) + 1 ≤ (r.val : ℝ) := by exact_mod_cast hgt
                rw [abs_of_pos (by linarith)]; linarith
            have htri : |(r.val : ℝ) - (z : ℝ)| ≤ |t - (r.val : ℝ)| + |t - (z : ℝ)| := by
              have : (r.val : ℝ) - (z : ℝ) = (t - (z : ℝ)) - (t - (r.val : ℝ)) := by ring
              calc
                |(r.val : ℝ) - (z : ℝ)| = |(t - (z : ℝ)) - (t - (r.val : ℝ))| := by rw [this]
                _ ≤ |t - (z : ℝ)| + |t - (r.val : ℝ)| := abs_sub _ _
                _ = |t - (r.val : ℝ)| + |t - (z : ℝ)| := add_comm _ _
            linarith
    let blockOf : K → Option (Fin k) := fun q ↦
      if h : ∃ i : Fin k, (i.val : ℝ) * Δ < coord q ∧ coord q < ((i.val : ℝ) + 1) * Δ then
        some (Classical.choose h)
      else none
    have hblockOf_some : ∀ (q : K) (i : Fin k),
        blockOf q = some i ↔ (i.val : ℝ) * Δ < coord q ∧ coord q < ((i.val : ℝ) + 1) * Δ := by
      intro q i
      constructor
      · intro h
        dsimp only [blockOf] at h
        split_ifs at h with hex
        · rw [← Option.some.inj h]
          exact Classical.choose_spec hex
      · intro hi
        have hex : ∃ j : Fin k, (j.val : ℝ) * Δ < coord q ∧ coord q < ((j.val : ℝ) + 1) * Δ :=
          ⟨i, hi⟩
        dsimp only [blockOf]
        simp only [hex, ↓reduceDIte]
        congr 1
        have hj := Classical.choose_spec hex
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · have hle : ((Classical.choose hex).val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast hlt
          nlinarith
        · have hle : ((i.val : ℝ) + 1) ≤ ((Classical.choose hex).val : ℝ) := by exact_mod_cast hgt
          nlinarith
    let Hits : Fin k → K → Fin B → Prop := fun i q a ↦
      |coord q - hidCoord i a| < |coord q - sentCoord (baseIdx q)|
    let o : (Fin k → Fin B) → K → E := blockOracle baseOracle blockOf Hits hidPt
    have ho_nn : ∀ u : Fin k → Fin B, IsNearestNeighborMap K (Hseq u).toSet (o u) := fun u ↦ by
      refine isNearestNeighborMap_iff_norm.mpr fun q ↦ ?_
      have hsent_in : ∀ r : Fin mSent, sentPt r ∈ (Hseq u).toSet := fun r ↦ by
        rw [hH_toSet]; exact Or.inl ⟨r, rfl⟩
      have hhid_in : ∀ i : Fin k, hidPt i (u i) ∈ (Hseq u).toSet := fun i ↦ by
        rw [hH_toSet]; exact Or.inr ⟨i, rfl⟩
      have hother_hid : ∀ j : Fin k, blockOf q ≠ some j →
          |coord q - sentCoord (baseIdx q)| ≤ |coord q - hidCoord j (u j)| := by
        intro j hne
        have hnot : ¬ ((j.val : ℝ) * Δ < coord q ∧ coord q < ((j.val : ℝ) + 1) * Δ) :=
          fun h ↦ hne ((hblockOf_some q j).mpr h)
        obtain ⟨hlo, hhi⟩ := hhid_bounds j (u j)
        by_cases hle : coord q ≤ (j.val : ℝ) * Δ
        · have h1 := hbase_min q ⟨j.val, by omega⟩
          have h2 : |coord q - (j.val : ℝ) * Δ| ≤ |coord q - hidCoord j (u j)| := by
            rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
            linarith
          exact h1.trans h2
        · push Not at hle
          have hge : ((j.val : ℝ) + 1) * Δ ≤ coord q := by
            by_contra hlt; push Not at hlt; exact hnot ⟨hle, hlt⟩
          have h1 := hbase_min q ⟨j.val + 1, by omega⟩
          have h2 : |coord q - (((j.val + 1 : ℕ) : ℝ) * Δ)| ≤ |coord q - hidCoord j (u j)| := by
            have hcast : ((j.val + 1 : ℕ) : ℝ) = (j.val : ℝ) + 1 := by push_cast; ring
            rw [hcast, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
            linarith
          exact h1.trans h2
      cases hbq : blockOf q with
      | none =>
        have hoq : o u q = baseOracle q := by simp [o, blockOracle_eq, hbq]
        rw [hoq]
        refine ⟨hsent_in (baseIdx q), fun h hh ↦ ?_⟩
        rw [hH_toSet] at hh
        rcases hh with ⟨r, rfl⟩ | ⟨j, rfl⟩
        · exact (hcoord_dist q (hsent_mem (baseIdx q)) (hsent_mem r)).mpr (hbase_min q r)
        · exact (hcoord_dist q (hsent_mem (baseIdx q)) (hhid_mem j (u j))).mpr
            (hother_hid j (by simp [hbq]))
      | some i =>
        by_cases hhit : Hits i q (u i)
        · have hoq : o u q = hidPt i (u i) := by simp [o, blockOracle_eq, hbq, hhit]
          rw [hoq]
          refine ⟨hhid_in i, fun h hh ↦ ?_⟩
          rw [hH_toSet] at hh
          rcases hh with ⟨r, rfl⟩ | ⟨j, rfl⟩
          · exact (hcoord_dist q (hhid_mem i (u i)) (hsent_mem r)).mpr
              (hhit.le.trans (hbase_min q r))
          · by_cases hji : j = i
            · subst hji; exact le_rfl
            · exact (hcoord_dist q (hhid_mem i (u i)) (hhid_mem j (u j))).mpr
                (hhit.le.trans (hother_hid j (by simp [hbq, Ne.symm hji])))
        · have hoq : o u q = baseOracle q := by simp [o, blockOracle_eq, hbq, hhit]
          rw [hoq]
          refine ⟨hsent_in (baseIdx q), fun h hh ↦ ?_⟩
          rw [hH_toSet] at hh
          rcases hh with ⟨r, rfl⟩ | ⟨j, rfl⟩
          · exact (hcoord_dist q (hsent_mem (baseIdx q)) (hsent_mem r)).mpr (hbase_min q r)
          · by_cases hji : j = i
            · subst hji
              exact (hcoord_dist q (hsent_mem (baseIdx q)) (hhid_mem j (u j))).mpr
                (le_of_not_gt hhit)
            · exact (hcoord_dist q (hsent_mem (baseIdx q)) (hhid_mem j (u j))).mpr
                (hother_hid j (by simp [hbq, Ne.symm hji]))
    have hfl_meas : Measurable fun q : K ↦ ⌊coord q / Δ + 1 / 2⌋ :=
      Int.measurable_floor.comp ((hcoord_meas.div_const Δ).add_const _)
    have hbase_meas : Measurable baseOracle :=
      (measurable_from_top (f := fun z : ℤ ↦ sentPt (baseIdxOfInt z))).comp hfl_meas
    have hsc_meas : Measurable fun q : K ↦ sentCoord (baseIdx q) :=
      (measurable_from_top (f := fun z : ℤ ↦ sentCoord (baseIdxOfInt z))).comp hfl_meas
    have ho_meas : Measurable (Function.uncurry o) := by
      refine measurable_uncurry_discrete fun u ↦ ?_
      have hfin_ite : ∀ s : Finset (Fin k), Measurable fun q : K ↦
          match blockOf q with
          | none => baseOracle q
          | some i =>
            if i ∈ s then (if Hits i q (u i) then hidPt i (u i) else baseOracle q)
            else baseOracle q := by
        intro s
        induction s using Finset.induction with
        | empty =>
          have : (fun q : K ↦ match blockOf q with
              | none => baseOracle q
              | some i => if i ∈ (∅ : Finset (Fin k)) then
                  (if Hits i q (u i) then hidPt i (u i) else baseOracle q)
                else baseOracle q) = baseOracle := by
            funext q; cases blockOf q <;> simp
          rw [this]
          exact hbase_meas
        | insert a s ha ih =>
          have hblk_a : MeasurableSet {q : K | blockOf q = some a} := by
            have heq : {q : K | blockOf q = some a} =
                coord ⁻¹' Set.Ioo ((a.val : ℝ) * Δ) (((a.val : ℝ) + 1) * Δ) := by
              ext q; exact hblockOf_some q a
            rw [heq]
            exact hcoord_meas measurableSet_Ioo
          have hhit_a : MeasurableSet {q : K | Hits a q (u a)} :=
            measurableSet_lt (continuous_abs.measurable.comp (hcoord_meas.sub measurable_const))
              (continuous_abs.measurable.comp (hcoord_meas.sub hsc_meas))
          have hbr_a : Measurable fun q : K ↦
              if Hits a q (u a) then hidPt a (u a) else baseOracle q :=
            Measurable.ite hhit_a measurable_const hbase_meas
          have hpiece :
              (fun q : K ↦ match blockOf q with
                | none => baseOracle q
                | some i => if i ∈ insert a s then
                    (if Hits i q (u i) then hidPt i (u i) else baseOracle q)
                  else baseOracle q) =
              Set.piecewise {q : K | blockOf q = some a}
                (fun q : K ↦ if Hits a q (u a) then hidPt a (u a) else baseOracle q)
                (fun q : K ↦ match blockOf q with
                  | none => baseOracle q
                  | some i => if i ∈ s then
                      (if Hits i q (u i) then hidPt i (u i) else baseOracle q)
                    else baseOracle q) := by
            funext q
            by_cases hqa : blockOf q = some a
            · simp [Set.piecewise, hqa]
            · simp only [Set.piecewise, mem_ofPred_eq, hqa, ite_false]
              cases hbq : blockOf q with
              | none => rfl
              | some i =>
                have hia : i ≠ a := fun h ↦ hqa (hbq.trans (congrArg some h))
                simp [Finset.mem_insert, hia]
          rw [hpiece]
          exact Measurable.piecewise hblk_a hbr_a ih
      have heq : o u = fun q : K ↦ match blockOf q with
          | none => baseOracle q
          | some i => if i ∈ (Finset.univ : Finset (Fin k)) then
              (if Hits i q (u i) then hidPt i (u i) else baseOracle q)
            else baseOracle q := by
        funext q; cases h : blockOf q <;> simp [o, blockOracle_eq, h]
      rw [heq]
      exact hfin_ite Finset.univ
    have hrec_u : ∀ u : Fin k → Fin B, R.QueryBound (o u) M ∧
        ENNReal.ofReal p ≤ R.prob {ω | ∃ out : FinSeq E,
          (R.alg ω).Outputs (o u) out ∧ out.toSet = (Hseq u).toSet} := fun u ↦ by
      refine hrec (Hseq u).toSet (o u) ?_ (Hseq u).toSet_finite (hH_card u) (ho_nn u)
      intro x hx
      rw [hH_toSet] at hx
      rcases hx with ⟨r, rfl⟩ | ⟨i, rfl⟩
      · exact hseg (sentCoord r) (hsent_mem r)
      · exact hseg (hidCoord i (u i)) (hhid_mem i (u i))
    let S : Set (Ω × (Fin k → Fin B)) := {x | ∃ out : FinSeq E,
      (R.alg x.1).Outputs (o x.2) out ∧ out.toSet = (Hseq x.2).toSet}
    have hS_meas : MeasurableSet S :=
      measurableSet_recovery_param R hR ho_meas (fun _ _ ↦ MeasurableSet.of_discrete)
        (fun u ↦ (hrec_u u).1)
    have hdet : ∀ ω : Ω,
        Measure.pi (fun _ : Fin k ↦ ν) {u : Fin k → Fin B | (ω, u) ∈ S} ≤
          ENNReal.ofReal ((k : ℝ) / (B : ℝ)) := by
      intro ω
      set alg := R.alg ω
      set Eω := {u : Fin k → Fin B | (ω, u) ∈ S}
      have hcov : Eω ⊆ ⋃ i₀ : Fin k,
          Eω ∩ {u | i₀ ∉ simHitSet alg baseOracle blockOf Hits hidPt u M initSimState} := by
        intro u hu
        have hcard := simHitSet_card_le alg baseOracle blockOf Hits hidPt u M initSimState
        have hex : ∃ i₀ : Fin k,
            i₀ ∉ simHitSet alg baseOracle blockOf Hits hidPt u M initSimState := by
          by_contra hall
          push Not at hall
          have huniv : Finset.univ ⊆ simHitSet alg baseOracle blockOf Hits hidPt u M initSimState :=
            fun i _ ↦ hall i
          have hle := Finset.card_le_card huniv
          rw [Finset.card_univ, Fintype.card_fin] at hle
          omega
        obtain ⟨i₀, hi₀⟩ := hex
        exact mem_iUnion.mpr ⟨i₀, hu, hi₀⟩
      have hpiece_le : ∀ i₀ : Fin k,
          Measure.pi (fun _ : Fin k ↦ ν)
            (Eω ∩ {u | i₀ ∉ simHitSet alg baseOracle blockOf Hits hidPt u M initSimState}) ≤
            ENNReal.ofReal ((1 : ℝ) / (B : ℝ)) := by
        intro i₀
        set Si := Eω ∩ {u | i₀ ∉ simHitSet alg baseOracle blockOf Hits hidPt u M initSimState}
        rw [measure_pi_eq_lintegral_update_symm ν i₀ MeasurableSet.of_discrete]
        have hslice : ∀ u : Fin k → Fin B,
            ν {a : Fin B | Function.update u i₀ a ∈ Si} ≤ ENNReal.ofReal ((1 : ℝ) / (B : ℝ)) := by
          intro u
          let oMask : K → E := fun q ↦
            if blockOf q = some i₀ then baseOracle q else o u q
          have hoMask_eq : ∀ a q,
              (if blockOf q = some i₀ then baseOracle q
                else o (Function.update u i₀ a) q) = oMask q := fun a q ↦ by
            by_cases hbi : blockOf q = some i₀
            · simp [oMask, hbi]
            · simp only [oMask, hbi, ↓reduceIte]
              cases hbq : blockOf q with
              | none => simp [o, blockOracle_eq, hbq]
              | some j =>
                have hji : j ≠ i₀ := fun h ↦ hbi (hbq.trans (congrArg some h))
                simp [o, blockOracle_eq, hbq, hji]
          let stMask := simRun alg oMask M initSimState
          cases houtM : finalOutput alg stMask with
          | none =>
            have hemp : {a : Fin B | Function.update u i₀ a ∈ Si} = ∅ := by
              ext a
              simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
              intro ha
              obtain ⟨out, hout, _⟩ := ha.1
              have hqb :=
                (RandomizedQueryAlg.queryBound_iff.mp (hrec_u (Function.update u i₀ a)).1) ω
              have hfin := finalOutput_simRun_eq_some_of_outputs hqb hout
              have hsim := simRun_eq_of_notMem_simHitSet alg baseOracle blockOf Hits hidPt i₀
                (Function.update u i₀ a) M initSimState ha.2
              have hfn : (fun q ↦ if blockOf q = some i₀ then baseOracle q
                  else o (Function.update u i₀ a) q) = oMask := funext (hoMask_eq a)
              rw [hfn] at hsim
              change finalOutput alg (simRun alg (o (Function.update u i₀ a)) M initSimState) =
                some out at hfin
              rw [hsim] at hfin
              change finalOutput alg stMask = some out at hfin
              rw [houtM] at hfin
              simp at hfin
            rw [hemp, measure_empty]
            exact zero_le
          | some out =>
            have hsubsing : {a : Fin B | Function.update u i₀ a ∈ Si}.Subsingleton := by
              intro a₁ ha₁ a₂ ha₂
              obtain ⟨out₁, hout₁, hset₁⟩ := ha₁.1
              obtain ⟨out₂, hout₂, hset₂⟩ := ha₂.1
              have hqb₁ :=
                (RandomizedQueryAlg.queryBound_iff.mp (hrec_u (Function.update u i₀ a₁)).1) ω
              have hqb₂ :=
                (RandomizedQueryAlg.queryBound_iff.mp (hrec_u (Function.update u i₀ a₂)).1) ω
              have h1 := finalOutput_simRun_eq_some_of_outputs hqb₁ hout₁
              have h2 := finalOutput_simRun_eq_some_of_outputs hqb₂ hout₂
              have hsim₁ := simRun_eq_of_notMem_simHitSet alg baseOracle blockOf Hits hidPt i₀
                (Function.update u i₀ a₁) M initSimState ha₁.2
              have hsim₂ := simRun_eq_of_notMem_simHitSet alg baseOracle blockOf Hits hidPt i₀
                (Function.update u i₀ a₂) M initSimState ha₂.2
              have hfn₁ : (fun q ↦ if blockOf q = some i₀ then baseOracle q
                  else o (Function.update u i₀ a₁) q) = oMask := funext (hoMask_eq a₁)
              have hfn₂ : (fun q ↦ if blockOf q = some i₀ then baseOracle q
                  else o (Function.update u i₀ a₂) q) = oMask := funext (hoMask_eq a₂)
              rw [hfn₁] at hsim₁; rw [hfn₂] at hsim₂
              rw [hsim₁] at h1; rw [hsim₂] at h2
              change finalOutput alg stMask = some out₁ at h1
              change finalOutput alg stMask = some out₂ at h2
              rw [houtM] at h1 h2
              have heq_set : (Hseq (Function.update u i₀ a₁)).toSet =
                  (Hseq (Function.update u i₀ a₂)).toSet := by
                rw [← hset₁, ← hset₂, ← Option.some.inj h1, ← Option.some.inj h2]
              have hmem : hidPt i₀ a₁ ∈ (Hseq (Function.update u i₀ a₂)).toSet := by
                rw [← heq_set, hH_toSet]
                exact Or.inr ⟨i₀, by simp⟩
              rw [hH_toSet] at hmem
              rcases hmem with ⟨r, hr⟩ | ⟨j, hj⟩
              · exfalso
                have hc := hpt_inj hr
                obtain ⟨hlo, hhi⟩ := hhid_bounds i₀ a₁
                rcases le_or_gt r.val i₀.val with hle | hgt
                · have hleR : (r.val : ℝ) ≤ (i₀.val : ℝ) := by exact_mod_cast hle
                  dsimp only [sentCoord] at hc; nlinarith
                · have hgeR : ((i₀.val : ℝ) + 1) ≤ (r.val : ℝ) := by exact_mod_cast hgt
                  dsimp only [sentCoord] at hc; nlinarith
              · by_cases hji : j = i₀
                · subst hji
                  simp only [Function.update_self] at hj
                  exact (hhid_inj j hj).symm
                · exfalso
                  have hc := hpt_inj hj
                  obtain ⟨hlo₁, hhi₁⟩ := hhid_bounds i₀ a₁
                  obtain ⟨hlo₂, hhi₂⟩ := hhid_bounds j (Function.update u i₀ a₂ j)
                  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hji) with hlt | hgt
                  · have : ((j.val : ℝ) + 1) ≤ (i₀.val : ℝ) := by exact_mod_cast hlt
                    nlinarith
                  · have : ((i₀.val : ℝ) + 1) ≤ (j.val : ℝ) := by exact_mod_cast hgt
                    nlinarith
            rcases hsubsing.eq_empty_or_singleton with hemp | ⟨a₀, ha₀⟩
            · rw [hemp, measure_empty]; exact zero_le
            · rw [ha₀]
              simp only [ν, smul_apply, smul_eq_mul]
              rw [Measure.count_singleton' MeasurableSet.of_discrete, mul_one]
              rw [ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < (B : ℝ)),
                ENNReal.ofReal_one, ENNReal.ofReal_natCast, one_div]
        calc
          ∫⁻ u, ν {a : Fin B | Function.update u i₀ a ∈ Si} ∂(Measure.pi fun _ : Fin k ↦ ν)
              ≤ ∫⁻ _ : Fin k → Fin B, ENNReal.ofReal ((1 : ℝ) / (B : ℝ))
                  ∂(Measure.pi fun _ : Fin k ↦ ν) := lintegral_mono hslice
          _ = ENNReal.ofReal ((1 : ℝ) / (B : ℝ)) := by simp
      calc
        Measure.pi (fun _ : Fin k ↦ ν) Eω
            ≤ Measure.pi (fun _ : Fin k ↦ ν) (⋃ i₀ : Fin k,
                Eω ∩ {u | i₀ ∉ simHitSet alg baseOracle blockOf Hits hidPt u M initSimState}) :=
              measure_mono hcov
        _ ≤ ∑' i₀ : Fin k, Measure.pi (fun _ : Fin k ↦ ν)
              (Eω ∩ {u | i₀ ∉ simHitSet alg baseOracle blockOf Hits hidPt u M initSimState}) :=
              measure_iUnion_le _
        _ = ∑ i₀ : Fin k, Measure.pi (fun _ : Fin k ↦ ν)
              (Eω ∩ {u | i₀ ∉ simHitSet alg baseOracle blockOf Hits hidPt u M initSimState}) :=
              tsum_fintype _
        _ ≤ ∑ _i₀ : Fin k, ENNReal.ofReal ((1 : ℝ) / (B : ℝ)) :=
              Finset.sum_le_sum fun i₀ _ ↦ hpiece_le i₀
        _ = (k : ℝ≥0∞) * ENNReal.ofReal ((1 : ℝ) / (B : ℝ)) := by simp
        _ = ENNReal.ofReal ((k : ℝ) / (B : ℝ)) := by
              rw [← ENNReal.ofReal_natCast k, ← ENNReal.ofReal_mul (Nat.cast_nonneg k)]
              congr 1; ring
    have hyao := yao_lower_bound (P := R.prob) (μ := Measure.pi fun _ : Fin k ↦ ν)
      hS_meas (fun u ↦ (hrec_u u).2) hdet
    have hp_le := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hyao
    linarith

/-- Specialization of `segment_lower_bound` to any inner-product space `E` and any domain `K ⊆ E`
containing a line segment `{c + t • e | t ∈ [0, L]}` (`L > 0`, `e ≠ 0`), using orthogonal
projection onto `e`. -/
theorem segment_lower_bound_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E} {c e : E} {L : ℝ} (he : e ≠ 0) (hL : 0 < L)
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) L, c + t • e ∈ K)
    {p : ℝ} (hp : 0 < p) {n : ℕ} (hn : 2 ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] (R : RandomizedQueryAlg Ω K E (FinSeq E)) (M : ℕ)
    (hR : R.IsMeasurable)
    (hrec : ∀ (H : Set E) (o : K → E), H ⊆ K → H.Finite → H.ncard = n →
      IsNearestNeighborMap K H o →
      R.QueryBound o M ∧
      ENNReal.ofReal p ≤ R.prob {ω | ∃ out : FinSeq E,
        (R.alg ω).Outputs o out ∧ out.toSet = H}) :
    (n : ℝ) / 4 ≤ (M : ℝ) := by
  let coord : K → ℝ := fun q ↦ ⟪(q : E) - c, e⟫ / ‖e‖ ^ 2
  have hcoord_meas : Measurable coord := by
    have hcont : Continuous coord :=
      ((continuous_subtype_val.sub continuous_const).inner continuous_const).div_const _
    exact hcont.measurable
  refine segment_lower_bound he hL hseg coord hcoord_meas ?_ hp hn R M hR hrec
  intro q s₁ s₂ _ _
  have he2 : (0 : ℝ) < ‖e‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr he)
  have hsq : ∀ s : ℝ,
      ‖(q : E) - (c + s • e)‖ ^ 2 =
        ‖(q : E) - c‖ ^ 2 - 2 * s * ⟪(q : E) - c, e⟫ + s ^ 2 * ‖e‖ ^ 2 := fun s ↦ by
    have heq : (q : E) - (c + s • e) = ((q : E) - c) - s • e := by abel
    rw [heq, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs]
    ring
  have hdiff : ∀ s : ℝ,
      ‖(q : E) - (c + s • e)‖ ^ 2 - (‖(q : E) - c‖ ^ 2 - (coord q) ^ 2 * ‖e‖ ^ 2) =
        (coord q - s) ^ 2 * ‖e‖ ^ 2 := fun s ↦ by
    rw [hsq s]
    dsimp only [coord]
    field_simp [he2.ne']
    ring
  have hiff1 : ‖(q : E) - (c + s₁ • e)‖ ≤ ‖(q : E) - (c + s₂ • e)‖ ↔
      ‖(q : E) - (c + s₁ • e)‖ ^ 2 ≤ ‖(q : E) - (c + s₂ • e)‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).symm
  have hiff2 : |coord q - s₁| ≤ |coord q - s₂| ↔
      (coord q - s₁) ^ 2 ≤ (coord q - s₂) ^ 2 := by
    rw [← sq_abs (coord q - s₁), ← sq_abs (coord q - s₂)]
    exact (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).symm
  rw [hiff1, hiff2]
  have hd1 := hdiff s₁
  have hd2 := hdiff s₂
  constructor <;> intro h
  · nlinarith
  · nlinarith

end SegmentLowerBound

end Papers.arxiv_2608_07352
