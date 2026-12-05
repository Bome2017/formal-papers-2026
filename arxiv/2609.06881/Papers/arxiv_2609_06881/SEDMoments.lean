module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanne van Kempen, Jaron Sanders, Fiona
   Sloothaak, Maarten G. Wolf, "Learning Adaptive SED for heterogeneous load balancing",
   arXiv:2609.06881 (v1), https://arxiv.org/abs/2609.06881v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_06881.Defs
public import Papers.arxiv_2609_06881.ConcentrationAndExcursion
public import Papers.arxiv_2609_06881.SystemSpace
public import Papers.arxiv_2609_06881.SEDProcess
public import Papers.arxiv_2609_06881.SEDStability

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Moments of the First Entrance Time into $\{0\} \cup \mathcal{B}_r$ for $\mathrm{SED}(r)$

Proves the geometric tail decay, almost-sure finiteness, integrability, and explicit first- and
second-moment bounds for the first entrance time $T_{\mathbf{0} \cup \mathcal{B}_r}$ starting
from $\mathbf{y} \in \mathcal{C}_r$ under subcritical load $\lambda < \mu_1 + \mu_2$ and $r > 0$
(`\label{lem:bnd_hit_0B}`, `SEDPolicy.tex`, `Appendix.tex`) for `arXiv:2609.06881v1`, verified
under standard Lean axioms.

## Main declarations

`ae_sedEntranceTime_zero_union_boundarySetB_ne_top`, `lem_bnd_hit_0B`.

## Source correspondence

* `\label{lem:bnd_hit_0B}` (`SEDPolicy.tex`, `Appendix.tex`):
  `ae_sedEntranceTime_zero_union_boundarySetB_ne_top`, `lem_bnd_hit_0B`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_06881

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Binomial drain lower bound and Poisson thinning identity -/

private def binomDrain (u v : ℝ) (k n : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc n k, (Nat.choose k j : ℝ) * u ^ j * v ^ (k - j)

private lemma binomDrain_antitone {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (k : ℕ)
    {m n : ℕ} (hmn : m ≤ n) : binomDrain u v k n ≤ binomDrain u v k m :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left hmn)
    fun _ _ _ ↦ by positivity

private lemma binomDrain_zero_left (u v : ℝ) (k : ℕ) :
    binomDrain u v k 0 = (u + v) ^ k := by
  have hIcc : Finset.Icc 0 k = Finset.range (k + 1) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_range]; omega
  rw [binomDrain, hIcc, add_pow]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma binomDrain_succ_succ (u v : ℝ) (k m : ℕ) :
    u * binomDrain u v k m + v * binomDrain u v k (m + 1) = binomDrain u v (k + 1) (m + 1) := by
  symm
  have himg_succ : ∀ a b : ℕ, Finset.Icc (a + 1) (b + 1) = (Finset.Icc a b).image (· + 1) := by
    intro a b; ext j; simp only [Finset.mem_Icc, Finset.mem_image]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨j - 1, ⟨by omega, by omega⟩, by omega⟩,
      fun ⟨i, ⟨h1, h2⟩, h3⟩ ↦ by omega⟩
  rw [binomDrain, himg_succ m k, Finset.sum_image (fun _ _ _ _ h ↦ Nat.add_right_cancel h)]
  have hchoose : ∑ i ∈ Finset.Icc m k,
      (Nat.choose (k + 1) (i + 1) : ℝ) * u ^ (i + 1) * v ^ (k + 1 - (i + 1)) =
      ∑ i ∈ Finset.Icc m k, ((Nat.choose k i : ℝ) * u ^ (i + 1) * v ^ (k - i) +
        (Nat.choose k (i + 1) : ℝ) * u ^ (i + 1) * v ^ (k - i)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Nat.choose_succ_succ, Nat.cast_add, Nat.succ_sub_succ]; ring
  rw [hchoose, Finset.sum_add_distrib]
  have h1 : ∑ i ∈ Finset.Icc m k, (Nat.choose k i : ℝ) * u ^ (i + 1) * v ^ (k - i) =
      u * binomDrain u v k m := by
    rw [binomDrain, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ']; ring
  have h2 : ∑ i ∈ Finset.Icc m k, (Nat.choose k (i + 1) : ℝ) * u ^ (i + 1) * v ^ (k - i) =
      v * binomDrain u v k (m + 1) := by
    rcases lt_or_ge k m with hlt | hle
    · rw [binomDrain, Finset.Icc_eq_empty (by omega : ¬ m ≤ k),
        Finset.Icc_eq_empty (by omega : ¬ m + 1 ≤ k),
        Finset.sum_empty, Finset.sum_empty, mul_zero]
    · rcases eq_or_lt_of_le hle with rfl | hlt
      · rw [binomDrain, Finset.Icc_eq_empty (by omega : ¬ m + 1 ≤ m), Finset.sum_empty, mul_zero]
        simp [Nat.choose_succ_self]
      · have hsplit : Finset.Icc m k = insert k (Finset.Icc m (k - 1)) := by
          ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp; omega : k ∉ Finset.Icc m (k - 1)),
          Nat.choose_succ_self, Nat.cast_zero, zero_mul, zero_mul, zero_add]
        have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ k)).symm
        have hIcc_img : Finset.Icc (m + 1) k = (Finset.Icc m (k - 1)).image (· + 1) := by
          nth_rw 1 [hk1]; exact himg_succ m (k - 1)
        rw [binomDrain, hIcc_img, Finset.sum_image (fun _ _ _ _ h ↦ Nat.add_right_cancel h),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hik : i ≤ k - 1 := (Finset.mem_Icc.mp hi).2
        rw [show k - i = (k - (i + 1)) + 1 by omega, pow_succ']; ring
  rw [h1, h2]

private noncomputable def markChain (r : ℝ) (q : ℕ × ℕ) (z : ℕ → EventMark) : ℕ → ℕ × ℕ
  | 0 => q
  | m + 1 => sedMarkStep r (markChain r q z m) (z m)

private lemma sedEpochChain_eq_markChain (r : ℝ) (q : ℕ × ℕ) (m : ℕ) (ω : SystemSample) :
    sedEpochChain r q m ω = markChain r q (fun i ↦ epochMark i ω) m := by
  induction m with
  | zero => rw [sedEpochChain_zero, markChain]
  | succ m ih => rw [sedEpochChain_succ, ih, markChain]

private lemma measurable_markChain (r : ℝ) (q : ℕ × ℕ) (m : ℕ) :
    Measurable (fun z : ℕ → EventMark ↦ markChain r q z m) := by
  induction m with
  | zero => exact measurable_const
  | succ m ih =>
    exact (measurable_of_countable (fun p : (ℕ × ℕ) × EventMark ↦ sedMarkStep r p.1 p.2)).comp
      (ih.prodMk (measurable_pi_apply m))

private def markDrainSet (r : ℝ) (k : ℕ) (q : ℕ × ℕ) : Set (ℕ → EventMark) :=
  {z | (∀ i < k, z i ≠ EventMark.arrival) ∧ ∃ m ≤ k, markChain r q z m = (0, 0)}

private lemma measurableSet_markDrainSet (r : ℝ) (k : ℕ) (q : ℕ × ℕ) :
    MeasurableSet (markDrainSet r k q) := by
  have heq : markDrainSet r k q =
      (⋂ i ∈ Finset.range k, (fun z : ℕ → EventMark ↦ z i) ⁻¹' {EventMark.arrival}ᶜ) ∩
        (⋃ m ∈ Finset.Iic k, (fun z : ℕ → EventMark ↦ markChain r q z m) ⁻¹' {(0, 0)}) := by
    ext z
    simp only [markDrainSet, mem_ofPred_eq, mem_inter_iff, mem_iInter, Finset.mem_range,
      mem_preimage, mem_compl_iff, mem_singleton_iff, mem_iUnion, Finset.mem_Iic, ne_eq,
      exists_prop]
  rw [heq]
  exact (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
    (measurable_pi_apply i) (measurableSet_singleton _).compl).inter
      (MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun _ ↦
        (measurable_markChain r q m) (measurableSet_singleton (0, 0)))

private def drainEvent (r : ℝ) (k : ℕ) (q : ℕ × ℕ) : Set SystemSample :=
  {ω | (∀ i < k, epochMark i ω ≠ EventMark.arrival) ∧ ∃ m ≤ k, sedEpochChain r q m ω = (0, 0)}

private lemma drainEvent_eq_preimage (r : ℝ) (k : ℕ) (q : ℕ × ℕ) :
    drainEvent r k q = (fun ω i ↦ epochMark i ω) ⁻¹' markDrainSet r k q := by
  ext ω
  simp only [drainEvent, markDrainSet, mem_ofPred_eq, mem_preimage, sedEpochChain_eq_markChain]

private lemma measurableSet_drainEvent (r : ℝ) (k : ℕ) (q : ℕ × ℕ) :
    MeasurableSet (drainEvent r k q) := by
  rw [drainEvent_eq_preimage]
  exact (Measurable.of_eval measurable_epochMark) (measurableSet_markDrainSet r k q)

private lemma drainEvent_succ_zero (r : ℝ) (k : ℕ) :
    drainEvent r (k + 1) (0, 0) =
      ({ω | epochMark 0 ω = EventMark.serviceOne} ∪
        {ω | epochMark 0 ω = EventMark.serviceTwo}) ∩
        shiftSample 1 ⁻¹' drainEvent r k (0, 0) := by
  ext ω
  simp only [drainEvent, mem_ofPred_eq, mem_inter_iff, mem_union, mem_preimage]
  constructor
  · rintro ⟨harr, -⟩
    refine ⟨?_, ⟨fun i hi ↦ ?_, ⟨0, Nat.zero_le k, by simp⟩⟩⟩
    · cases h0 : epochMark 0 ω with
      | arrival => exact absurd h0 (harr 0 (Nat.zero_lt_succ k))
      | serviceOne => exact Or.inl rfl
      | serviceTwo => exact Or.inr rfl
    · rw [epochMark_shiftSample]; exact harr (1 + i) (by omega)
  · rintro ⟨h0, ⟨harr, -⟩⟩
    refine ⟨fun i hi ↦ ?_, ⟨0, Nat.zero_le (k + 1), by simp⟩⟩
    cases i with
    | zero =>
      exact fun ha ↦ by rcases h0 with h0 | h0 <;> exact EventMark.noConfusion (h0.symm.trans ha)
    | succ j =>
      have hj := harr j (by omega)
      rwa [epochMark_shiftSample, Nat.add_comm 1 j] at hj

private lemma drainEvent_succ_ne_zero (r : ℝ) (k : ℕ) {q : ℕ × ℕ} (hq : q ≠ (0, 0)) :
    drainEvent r (k + 1) q =
      ({ω | epochMark 0 ω = EventMark.serviceOne} ∩
        shiftSample 1 ⁻¹' drainEvent r k (sedMarkStep r q EventMark.serviceOne)) ∪
      ({ω | epochMark 0 ω = EventMark.serviceTwo} ∩
        shiftSample 1 ⁻¹' drainEvent r k (sedMarkStep r q EventMark.serviceTwo)) := by
  ext ω
  simp only [drainEvent, mem_ofPred_eq, mem_inter_iff, mem_union, mem_preimage]
  have hsh : ∀ m', sedEpochChain r q (m' + 1) ω =
      sedEpochChain r (sedMarkStep r q (epochMark 0 ω)) m' (shiftSample 1 ω) := fun m' ↦ by
    rw [Nat.add_comm m' 1, sedEpochChain_shiftSample, sedEpochChain_succ, sedEpochChain_zero]
  constructor
  · rintro ⟨harr, m, hm, hch⟩
    cases m with
    | zero => rw [sedEpochChain_zero] at hch; exact absurd hch hq
    | succ m' =>
      rw [hsh m'] at hch
      have harr' : ∀ i < k, epochMark i (shiftSample 1 ω) ≠ EventMark.arrival := fun i hi ↦ by
        rw [epochMark_shiftSample]; exact harr (1 + i) (by omega)
      cases h0 : epochMark 0 ω with
      | arrival => exact absurd h0 (harr 0 (Nat.zero_lt_succ k))
      | serviceOne => exact Or.inl ⟨rfl, harr', m', Nat.le_of_succ_le_succ hm, by rwa [h0] at hch⟩
      | serviceTwo => exact Or.inr ⟨rfl, harr', m', Nat.le_of_succ_le_succ hm, by rwa [h0] at hch⟩
  · have hback : ∀ a ≠ EventMark.arrival, epochMark 0 ω = a →
        ((∀ i < k, epochMark i (shiftSample 1 ω) ≠ EventMark.arrival) ∧
          ∃ m' ≤ k, sedEpochChain r (sedMarkStep r q a) m' (shiftSample 1 ω) = (0, 0)) →
        (∀ i < k + 1, epochMark i ω ≠ EventMark.arrival) ∧
          ∃ m ≤ k + 1, sedEpochChain r q m ω = (0, 0) := by
      rintro a ha_ne h0 ⟨harr, m', hm', hch⟩
      refine ⟨fun i hi ↦ ?_, m' + 1, Nat.succ_le_succ hm', ?_⟩
      · cases i with
        | zero => exact fun ha ↦ ha_ne (h0.symm.trans ha)
        | succ j =>
          have hj := harr j (by omega)
          rwa [epochMark_shiftSample, Nat.add_comm 1 j] at hj
      · rw [hsh m', h0]; exact hch
    rintro (⟨h0, h⟩ | ⟨h0, h⟩)
    · exact hback EventMark.serviceOne (by decide) h0 h
    · exact hback EventMark.serviceTwo (by decide) h0 h

private lemma measureReal_epochMark_zero_inter_shiftSample {lam μ₁ μ₂ : ℝ} (hlam : 0 < lam)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (a : EventMark) {B : Set SystemSample} (hB : MeasurableSet B) :
    (systemMeasure lam μ₁ μ₂).real ({ω | epochMark 0 ω = a} ∩ shiftSample 1 ⁻¹' B) =
      eventMarkWeight lam μ₁ μ₂ a * (systemMeasure lam μ₁ μ₂).real B := by
  let P := systemMeasure lam μ₁ μ₂
  have hA : MeasurableSet[epochFiltration 1] {ω | epochMark 0 ω = a} :=
    measurable_epochMark_epochFiltration 0 (measurableSet_singleton a)
  have hind := (Indep_iff _ _ P).mp (indep_epochFiltration_shiftSample hlam hμ₁ hμ₂ 1)
    {ω | epochMark 0 ω = a} (shiftSample 1 ⁻¹' B) hA ⟨B, hB, rfl⟩
  have hlaw : P.real {ω | epochMark 0 ω = a} = eventMarkWeight lam μ₁ μ₂ a := by
    rw [show {ω | epochMark 0 ω = a} = epochMark 0 ⁻¹' {a} from rfl, measureReal_def,
      ← Measure.map_apply (measurable_epochMark 0) (measurableSet_singleton a),
      (hasLaw_epochMark hlam hμ₁ hμ₂ 0).map_eq, ← measureReal_def,
      eventMarkMeasure_real_singleton hlam hμ₁ hμ₂ a]
  rw [measureReal_def, hind, ENNReal.toReal_mul, ← measureReal_def, hlaw,
    ← Measure.map_apply (measurable_shiftSample 1) hB,
    (measurePreserving_shiftSample hlam hμ₁ hμ₂ 1).map_eq, ← measureReal_def]

private lemma binomDrain_le_measureReal_drainEvent {lam μ₁ μ₂ r : ℝ} (hlam : 0 < lam)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (k : ℕ) :
    ∀ (q : ℕ × ℕ) (n : ℕ), q.1 + q.2 ≤ n →
      binomDrain (min μ₁ μ₂ / totalRate lam μ₁ μ₂)
        (max μ₁ μ₂ / totalRate lam μ₁ μ₂) k n ≤
        (systemMeasure lam μ₁ μ₂).real (drainEvent r k q) := by
  let P := systemMeasure lam μ₁ μ₂
  let Λ := totalRate lam μ₁ μ₂
  have hΛ : 0 < Λ := totalRate_pos hlam hμ₁ hμ₂
  let u : ℝ := min μ₁ μ₂ / Λ
  let v : ℝ := max μ₁ μ₂ / Λ
  have hu0 : 0 ≤ u := by positivity
  have hv0 : 0 ≤ v := by positivity
  have huv_eq : u + v = μ₁ / Λ + μ₂ / Λ := by
    dsimp only [u, v]; rw [← add_div, ← add_div, min_add_max]
  induction k with
  | zero =>
    intro q n hqn
    rcases eq_or_ne q (0, 0) with rfl | hq
    · have huniv : drainEvent r 0 (0, 0) = Set.univ := by ext ω; simp [drainEvent]
      have hle := binomDrain_antitone hu0 hv0 0 (Nat.zero_le n)
      rw [binomDrain_zero_left, pow_zero] at hle
      change binomDrain u v 0 n ≤ P.real (drainEvent r 0 (0, 0))
      rwa [huniv, probReal_univ]
    · have hn : 1 ≤ n := by rcases q with ⟨a, b⟩; simp only [ne_eq, Prod.mk.injEq] at hq; omega
      simp only [binomDrain, Finset.Icc_eq_empty (by omega : ¬ n ≤ 0), Finset.sum_empty]
      exact measureReal_nonneg
  | succ k ih =>
    intro q n hqn
    have hdisj_em : ∀ (B₁ B₂ : Set SystemSample),
        Disjoint ({ω | epochMark 0 ω = EventMark.serviceOne} ∩ shiftSample 1 ⁻¹' B₁)
          ({ω | epochMark 0 ω = EventMark.serviceTwo} ∩ shiftSample 1 ⁻¹' B₂) :=
      fun _ _ ↦ disjoint_left.mpr fun _ ⟨h1, _⟩ ⟨h2, _⟩ ↦
        EventMark.noConfusion ((h1 : epochMark 0 _ = _).symm.trans h2)
    have hm_em : ∀ a (B : Set SystemSample), MeasurableSet B →
        MeasurableSet ({ω | epochMark 0 ω = a} ∩ shiftSample 1 ⁻¹' B) := fun a B hB ↦
      (measurable_epochMark 0 (measurableSet_singleton a)).inter (measurable_shiftSample 1 hB)
    rcases eq_or_ne q (0, 0) with rfl | hq
    · have hprob : P.real (drainEvent r (k + 1) (0, 0)) =
          (μ₁ / Λ + μ₂ / Λ) * P.real (drainEvent r k (0, 0)) := by
        rw [drainEvent_succ_zero, union_inter_distrib_right,
          measureReal_union (hdisj_em _ _) (hm_em _ _ (measurableSet_drainEvent r k (0, 0))),
          measureReal_epochMark_zero_inter_shiftSample hlam hμ₁ hμ₂ _
            (measurableSet_drainEvent r k (0, 0)),
          measureReal_epochMark_zero_inter_shiftSample hlam hμ₁ hμ₂ _
            (measurableSet_drainEvent r k (0, 0)),
          eventMarkWeight_serviceOne, eventMarkWeight_serviceTwo]
        change μ₁ / (lam + μ₁ + μ₂) * P.real _ + μ₂ / (lam + μ₁ + μ₂) * P.real _ = _
        have hΛ_eq : Λ = lam + μ₁ + μ₂ := totalRate_apply lam μ₁ μ₂
        rw [hΛ_eq]; ring
      have hih := ih (0, 0) 0 (by simp)
      rw [binomDrain_zero_left] at hih
      change binomDrain u v (k + 1) n ≤ P.real (drainEvent r (k + 1) (0, 0))
      calc
        binomDrain u v (k + 1) n ≤ binomDrain u v (k + 1) 0 :=
          binomDrain_antitone hu0 hv0 (k + 1) (Nat.zero_le n)
        _ = (u + v) * (u + v) ^ k := by rw [binomDrain_zero_left, pow_succ']
        _ ≤ (u + v) * P.real (drainEvent r k (0, 0)) :=
          mul_le_mul_of_nonneg_left hih (add_nonneg hu0 hv0)
        _ = P.real (drainEvent r (k + 1) (0, 0)) := by rw [hprob, huv_eq]
    · have hn : 1 ≤ n := by rcases q with ⟨a, b⟩; simp only [ne_eq, Prod.mk.injEq] at hq; omega
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      let q₁ := sedMarkStep r q EventMark.serviceOne
      let q₂ := sedMarkStep r q EventMark.serviceTwo
      have hprob : P.real (drainEvent r (k + 1) q) =
          (μ₁ / Λ) * P.real (drainEvent r k q₁) + (μ₂ / Λ) * P.real (drainEvent r k q₂) := by
        rw [drainEvent_succ_ne_zero r k hq,
          measureReal_union (hdisj_em _ _) (hm_em _ _ (measurableSet_drainEvent r k q₂)),
          measureReal_epochMark_zero_inter_shiftSample hlam hμ₁ hμ₂ _
            (measurableSet_drainEvent r k q₁),
          measureReal_epochMark_zero_inter_shiftSample hlam hμ₁ hμ₂ _
            (measurableSet_drainEvent r k q₂),
          eventMarkWeight_serviceOne, eventMarkWeight_serviceTwo]
        change μ₁ / (lam + μ₁ + μ₂) * P.real _ + μ₂ / (lam + μ₁ + μ₂) * P.real _ = _
        have hΛ_eq : Λ = lam + μ₁ + μ₂ := totalRate_apply lam μ₁ μ₂
        rw [hΛ_eq]
      have hμ₁_ge : u ≤ μ₁ / Λ := div_le_div_of_nonneg_right (min_le_left _ _) hΛ.le
      have hμ₂_ge : u ≤ μ₂ / Λ := div_le_div_of_nonneg_right (min_le_right _ _) hΛ.le
      have hAB : binomDrain u v k (m + 1) ≤ binomDrain u v k m :=
        binomDrain_antitone hu0 hv0 k (Nat.le_succ m)
      have hcomb : ∀ (p₁ p₂ : ℝ), p₁ + p₂ = u + v → u ≤ p₁ →
          u * binomDrain u v k m + v * binomDrain u v k (m + 1) ≤
            p₁ * binomDrain u v k m + p₂ * binomDrain u v k (m + 1) := fun p₁ p₂ hsum hp₁ ↦ by
        have hdiff : p₁ * binomDrain u v k m + p₂ * binomDrain u v k (m + 1) -
            (u * binomDrain u v k m + v * binomDrain u v k (m + 1)) =
            (p₁ - u) * (binomDrain u v k m - binomDrain u v k (m + 1)) := by
          linear_combination (binomDrain u v k (m + 1)) * hsum
        nlinarith [mul_nonneg (sub_nonneg.mpr hp₁) (sub_nonneg.mpr hAB)]
      change binomDrain u v (k + 1) (m + 1) ≤ P.real (drainEvent r (k + 1) q)
      rw [hprob, ← binomDrain_succ_succ u v k m]
      have hq₁_eq : q₁ = (q.1 - 1, q.2) := sedMarkStep_serviceOne r q
      have hq₂_eq : q₂ = (q.1, q.2 - 1) := sedMarkStep_serviceTwo r q
      rcases q with ⟨a, b⟩
      simp only [ne_eq, Prod.mk.injEq] at hq
      by_cases ha : 0 < a <;> by_cases hb : 0 < b
      · have h1 := mul_le_mul_of_nonneg_left
          (ih q₁ m (by rw [hq₁_eq]; dsimp only; omega)) (by positivity : 0 ≤ μ₁ / Λ)
        have h2 := mul_le_mul_of_nonneg_left
          (ih q₂ m (by rw [hq₂_eq]; dsimp only; omega)) (by positivity : 0 ≤ μ₂ / Λ)
        have h12 : (u + v) * binomDrain u v k m ≤
            μ₁ / Λ * P.real (drainEvent r k q₁) + μ₂ / Λ * P.real (drainEvent r k q₂) := by
          rw [huv_eq, add_mul]; exact add_le_add h1 h2
        linarith [mul_le_mul_of_nonneg_left hAB hv0]
      · have ha' : 0 < a := by omega
        have h1 := mul_le_mul_of_nonneg_left
          (ih q₁ m (by rw [hq₁_eq]; dsimp only; omega)) (by positivity : 0 ≤ μ₁ / Λ)
        have h2 := mul_le_mul_of_nonneg_left
          (ih q₂ (m + 1) (by rw [hq₂_eq]; dsimp only; omega)) (by positivity : 0 ≤ μ₂ / Λ)
        exact (hcomb (μ₁ / Λ) (μ₂ / Λ) huv_eq.symm hμ₁_ge).trans (add_le_add h1 h2)
      · have hb' : 0 < b := by omega
        have h1 := mul_le_mul_of_nonneg_left
          (ih q₁ (m + 1) (by rw [hq₁_eq]; dsimp only; omega)) (by positivity : 0 ≤ μ₁ / Λ)
        have h2 := mul_le_mul_of_nonneg_left
          (ih q₂ m (by rw [hq₂_eq]; dsimp only; omega)) (by positivity : 0 ≤ μ₂ / Λ)
        exact (hcomb (μ₂ / Λ) (μ₁ / Λ) (by linarith [huv_eq]) hμ₂_ge).trans
          (by linarith [add_le_add h1 h2])
      · exact absurd ⟨by omega, by omega⟩ hq

private lemma poissonMeasure_Ici_eq_tsum (r : ℝ≥0) (n : ℕ) :
    poissonMeasure r (Set.Ici n) = ∑' j : ℕ, if n ≤ j then poissonMeasure r {j} else 0 := by
  let E : ℕ → Set ℕ := fun j ↦ if n ≤ j then {j} else ∅
  have hIci : Set.Ici n = ⋃ j : ℕ, E j := by
    ext j; simp only [Set.mem_Ici, mem_iUnion]
    by_cases hj : n ≤ j
    · exact ⟨fun _ ↦ ⟨j, by simp [E, hj]⟩, fun _ ↦ hj⟩
    · exact ⟨fun h ↦ absurd h hj, fun ⟨k, hk⟩ ↦ by
        dsimp only [E] at hk; split_ifs at hk with hk'
        · rw [mem_singleton_iff.mp hk]; exact hk'
        · simp at hk⟩
  have hdisj : Pairwise (Disjoint on E) := fun i j hij ↦ by
    dsimp only [Function.onFun, E]; split_ifs <;> simp [hij]
  rw [hIci, measure_iUnion hdisj fun j ↦ by dsimp only [E]; split_ifs <;> simp]
  exact tsum_congr fun j ↦ by dsimp only [E]; split_ifs <;> simp

private lemma poisson_binomDrain_eq {lam μ₁ μ₂ r : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) (hstab : lam < μ₁ + μ₂) (n : ℕ) :
    let Λ := totalRate lam μ₁ μ₂
    let ℓ := hitStepEll lam μ₁ μ₂ r
    let ℓ_nn := ℓ.toNNReal
    let M := ⌈max (1 / r) 1 * kappaBound lam μ₁ μ₂ r⌉₊
    ∑' k : ℕ, poissonMeasure (Λ.toNNReal * ℓ_nn) {k} *
        ENNReal.ofReal (binomDrain (min μ₁ μ₂ / Λ) (max μ₁ μ₂ / Λ) k n) =
      ENNReal.ofReal (Real.exp (-lam * ℓ)) * poissonMeasure (M : ℝ≥0) (Set.Ici n) := by
  intro Λ ℓ ℓ_nn M
  have hΛ : 0 < Λ := totalRate_pos hlam hμ₁ hμ₂
  have hℓ : 0 < ℓ := hitStepEll_pos hlam hμ₁ hμ₂ hstab
  have hm_pos : 0 < min μ₁ μ₂ := lt_min hμ₁ hμ₂
  let u : ℝ := min μ₁ μ₂ / Λ
  let v : ℝ := max μ₁ μ₂ / Λ
  let a_nn : ℝ≥0 := (M : ℝ≥0)
  let b_nn : ℝ≥0 := (max μ₁ μ₂ * ℓ).toNNReal
  let Λℓ_nn : ℝ≥0 := Λ.toNNReal * ℓ_nn
  have hℓ_eq : ℓ = (M : ℝ) / min μ₁ μ₂ := rfl
  have ha_real : (a_nn : ℝ) = min μ₁ μ₂ * ℓ := by
    rw [NNReal.coe_natCast, hℓ_eq]; field_simp [hm_pos.ne']
  have hb_real : (b_nn : ℝ) = max μ₁ μ₂ * ℓ :=
    Real.coe_toNNReal _ (mul_nonneg (le_trans hμ₁.le (le_max_left _ _)) hℓ.le)
  have hΛℓ_real : (Λℓ_nn : ℝ) = Λ * ℓ := by
    simp only [Λℓ_nn, ℓ_nn, NNReal.coe_mul, Real.coe_toNNReal _ hΛ.le,
      Real.coe_toNNReal _ hℓ.le]
  have hsum_rates : lam * ℓ + (a_nn : ℝ) + (b_nn : ℝ) = (Λℓ_nn : ℝ) := by
    rw [ha_real, hb_real, hΛℓ_real, show Λ = lam + μ₁ + μ₂ from totalRate_apply _ _ _,
      add_assoc lam μ₁ μ₂, ← min_add_max μ₁ μ₂]
    ring
  have hterm : ∀ j m : ℕ,
      poissonMeasure Λℓ_nn {j + m} *
          ENNReal.ofReal ((Nat.choose (j + m) j : ℝ) * u ^ j * v ^ m) =
        ENNReal.ofReal (Real.exp (-lam * ℓ)) *
          (poissonMeasure a_nn {j} * poissonMeasure b_nn {m}) := fun j m ↦ by
    rw [poissonMeasure_singleton, poissonMeasure_singleton, poissonMeasure_singleton,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hch : (Nat.choose (j + m) j : ℝ) * (j.factorial : ℝ) * (m.factorial : ℝ) =
        ((j + m).factorial : ℝ) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right j m)
      rw [Nat.add_sub_cancel_left] at hnat
      exact_mod_cast hnat
    have hfac_eq : (Nat.choose (j + m) j : ℝ) / ((j + m).factorial : ℝ) =
        1 / ((j.factorial : ℝ) * (m.factorial : ℝ)) := by
      rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← mul_assoc, hch]
    have hexp : Real.exp (-(Λℓ_nn : ℝ)) =
        Real.exp (-lam * ℓ) * Real.exp (-(a_nn : ℝ)) * Real.exp (-(b_nn : ℝ)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; rw [neg_mul]; linarith [hsum_rates]
    have hu_eq : (Λℓ_nn : ℝ) * u = (a_nn : ℝ) := by
      rw [hΛℓ_real, ha_real]; dsimp only [u]; field_simp [hΛ.ne']
    have hv_eq : (Λℓ_nn : ℝ) * v = (b_nn : ℝ) := by
      rw [hΛℓ_real, hb_real]; dsimp only [v]; field_simp [hΛ.ne']
    calc
      Real.exp (-(Λℓ_nn : ℝ)) * (Λℓ_nn : ℝ) ^ (j + m) / ((j + m).factorial : ℝ) *
          ((Nat.choose (j + m) j : ℝ) * u ^ j * v ^ m)
          = Real.exp (-(Λℓ_nn : ℝ)) * ((Λℓ_nn : ℝ) * u) ^ j * ((Λℓ_nn : ℝ) * v) ^ m *
              ((Nat.choose (j + m) j : ℝ) / ((j + m).factorial : ℝ)) := by
            rw [pow_add, mul_pow, mul_pow]; ring
      _ = Real.exp (-lam * ℓ) * Real.exp (-(a_nn : ℝ)) * Real.exp (-(b_nn : ℝ)) *
            (a_nn : ℝ) ^ j * (b_nn : ℝ) ^ m * (1 / ((j.factorial : ℝ) * (m.factorial : ℝ))) := by
            rw [hexp, hu_eq, hv_eq, hfac_eq]
      _ = Real.exp (-lam * ℓ) *
            (Real.exp (-(a_nn : ℝ)) * (a_nn : ℝ) ^ j / (j.factorial : ℝ) *
              (Real.exp (-(b_nn : ℝ)) * (b_nn : ℝ) ^ m / (m.factorial : ℝ))) := by ring
  let F : ℕ × ℕ → ℝ≥0∞ := fun p ↦
    if n ≤ p.1 then ENNReal.ofReal (Real.exp (-lam * ℓ)) *
      (poissonMeasure a_nn {p.1} * poissonMeasure b_nn {p.2}) else 0
  have hfiber : ∀ k : ℕ,
      poissonMeasure Λℓ_nn {k} * ENNReal.ofReal (binomDrain u v k n) =
        ∑' p : {p : ℕ × ℕ // p.1 + p.2 = k}, F p.1 := fun k ↦ by
    let e : (Finset.Iic k) ≃ {p : ℕ × ℕ // p.1 + p.2 = k} :=
      { toFun := fun j ↦ ⟨(j.1, k - j.1), Nat.add_sub_cancel' (Finset.mem_Iic.mp j.2)⟩
        invFun := fun p ↦ ⟨p.1.1, Finset.mem_Iic.mpr (Nat.le.intro p.2)⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun ⟨⟨j, m⟩, hjm⟩ ↦
          Subtype.ext (Prod.ext rfl (by dsimp at hjm ⊢; omega)) }
    rw [← e.tsum_eq, tsum_fintype]
    change _ = ∑ j : ↥(Finset.Iic k), F (j.1, k - j.1)
    rw [Finset.sum_coe_sort (Finset.Iic k) (fun j ↦ F (j, k - j))]
    have hIcc_eq : Finset.Icc n k = (Finset.Iic k).filter (fun j ↦ n ≤ j) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_Iic]; omega
    rw [binomDrain, hIcc_eq, Finset.sum_filter,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by split_ifs <;> positivity), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    by_cases hnj : n ≤ j
    · simp only [F, hnj, ↓reduceIte]
      have hjk : j ≤ k := Finset.mem_Iic.mp hj
      have hterm_j := hterm j (k - j)
      rwa [Nat.add_sub_cancel' hjk] at hterm_j
    · simp [F, hnj]
  change ∑' k : ℕ, poissonMeasure Λℓ_nn {k} * ENNReal.ofReal (binomDrain u v k n) =
    ENNReal.ofReal (Real.exp (-lam * ℓ)) * poissonMeasure a_nn (Set.Ici n)
  calc
    ∑' k : ℕ, poissonMeasure Λℓ_nn {k} * ENNReal.ofReal (binomDrain u v k n)
        = ∑' k : ℕ, ∑' p : (fun p : ℕ × ℕ ↦ p.1 + p.2) ⁻¹' {k}, F p.1 := tsum_congr hfiber
    _ = ∑' p : ℕ × ℕ, F p := tsum_fiberwise F (fun p : ℕ × ℕ ↦ p.1 + p.2)
    _ = ∑' j : ℕ, ∑' m : ℕ, F (j, m) := tsum_prod'
    _ = ∑' j : ℕ, (if n ≤ j then ENNReal.ofReal (Real.exp (-lam * ℓ)) *
          poissonMeasure a_nn {j} * (∑' m : ℕ, poissonMeasure b_nn {m}) else 0) := by
          refine tsum_congr fun j ↦ ?_
          by_cases hnj : n ≤ j
          · simp only [F, hnj, ↓reduceIte, mul_assoc, ENNReal.tsum_mul_left]
          · simp [F, hnj]
    _ = ENNReal.ofReal (Real.exp (-lam * ℓ)) * poissonMeasure a_nn (Set.Ici n) := by
          have hb_univ : (∑' m : ℕ, poissonMeasure b_nn {m}) = 1 := by
            have h0 := poissonMeasure_Ici_eq_tsum b_nn 0
            have hIci0 : Set.Ici (0 : ℕ) = Set.univ := by ext m; simp
            simp only [Nat.zero_le, ↓reduceIte, hIci0, measure_univ] at h0
            exact h0.symm
          simp_rw [hb_univ, mul_one]
          rw [show (fun j : ℕ ↦ if n ≤ j then ENNReal.ofReal (Real.exp (-lam * ℓ)) *
              poissonMeasure a_nn {j} else 0) =
              fun j : ℕ ↦ ENNReal.ofReal (Real.exp (-lam * ℓ)) *
                (if n ≤ j then poissonMeasure a_nn {j} else 0) from
              funext fun j ↦ by split_ifs <;> simp,
            ENNReal.tsum_mul_left, poissonMeasure_Ici_eq_tsum]

/-! ### 2. One-horizon drain bound and geometric tail decay on $\mathcal{C}_r$ -/

private lemma one_horizon_drain_bound {lam μ₁ μ₂ r : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) (hstab : lam < μ₁ + μ₂) (hr : 0 < r) {y : ℕ × ℕ}
    (hy : y ∈ compactSetC lam μ₁ μ₂ r) :
    let ℓ := hitStepEll lam μ₁ μ₂ r
    (1 / 2 : ℝ) * Real.exp (-lam * ℓ) ≤
      (systemMeasure lam μ₁ μ₂).real
        {ω | sedEntranceTime r y ({(0, 0)} ∪ boundarySetB lam μ₁ μ₂ r) ω ≤
          (ℓ.toNNReal : WithTop ℝ≥0)} := by
  intro ℓ
  let P := systemMeasure lam μ₁ μ₂
  let A : Set (ℕ × ℕ) := {(0, 0)} ∪ boundarySetB lam μ₁ μ₂ r
  let Λ := totalRate lam μ₁ μ₂
  let ℓ_nn := ℓ.toNNReal
  let M := ⌈max (1 / r) 1 * kappaBound lam μ₁ μ₂ r⌉₊
  have hsum_y : y.1 + y.2 ≤ M := by
    have hy' : r * (y.1 : ℝ) + (y.2 : ℝ) ≤ kappaBound lam μ₁ μ₂ r := hy
    have hmax1 : 1 / r ≤ max (1 / r) 1 := le_max_left _ _
    have hmax2 : (1 : ℝ) ≤ max (1 / r) 1 := le_max_right _ _
    have hsum_real : (y.1 : ℝ) + (y.2 : ℝ) ≤ max (1 / r) 1 * kappaBound lam μ₁ μ₂ r := by
      have hy1 : (y.1 : ℝ) = (1 / r) * (r * (y.1 : ℝ)) := by field_simp
      nlinarith [mul_le_mul_of_nonneg_right hmax1 (by positivity : 0 ≤ r * (y.1 : ℝ)),
        mul_le_mul_of_nonneg_right hmax2 (Nat.cast_nonneg (α := ℝ) y.2),
        mul_le_mul_of_nonneg_left hy' (by positivity : 0 ≤ max (1 / r) 1)]
    exact_mod_cast hsum_real.trans (Nat.le_ceil _)
  let E_good : Set SystemSample :=
    {ω | (∀ i, 0 < epochDelta i ω) ∧ Tendsto (fun n ↦ epochTime n ω) atTop atTop}
  let E_drain : Set SystemSample := {ω | ω ∈ drainEvent r (epochCount ℓ_nn ω) y}
  let E_hit : Set SystemSample := {ω | sedEntranceTime r y A ω ≤ (ℓ_nn : WithTop ℝ≥0)}
  have hsub : E_good ∩ E_drain ⊆ E_hit := by
    rintro ω ⟨⟨hpos, hω⟩, -, m, hm, hch⟩
    change sedEntranceTime r y A ω ≤ (ℓ_nn : WithTop ℝ≥0)
    rw [sedEntranceTime_apply]
    exact (hittingAfter_le_of_mem (u := sedQueueProcess r y) (s := A) zero_le
      (by rw [sedQueueProcess_epochTime r y hpos hω m, hch]; exact Or.inl rfl)).trans
      (WithTop.coe_le_coe.mpr ((le_epochCount_iff hω).mp hm))
  have hE_drain_eq : E_drain = ⋃ k : ℕ, ({ω | epochCount ℓ_nn ω = k} ∩ drainEvent r k y) := by
    ext ω; simp only [E_drain, mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    exact ⟨fun h ↦ ⟨epochCount ℓ_nn ω, rfl, h⟩, fun ⟨k, hk, h⟩ ↦ hk ▸ h⟩
  have hE_disj : Pairwise fun k₁ k₂ : ℕ ↦
      Disjoint ({ω | epochCount ℓ_nn ω = k₁} ∩ drainEvent r k₁ y)
        ({ω | epochCount ℓ_nn ω = k₂} ∩ drainEvent r k₂ y) :=
    fun _ _ hne ↦ disjoint_left.mpr fun _ ⟨h1, _⟩ ⟨h2, _⟩ ↦
      hne ((h1 : epochCount ℓ_nn _ = _).symm.trans h2)
  have hE_meas : ∀ k : ℕ, MeasurableSet ({ω | epochCount ℓ_nn ω = k} ∩ drainEvent r k y) :=
    fun k ↦ (measurable_epochCount ℓ_nn (measurableSet_singleton k)).inter
      (measurableSet_drainEvent r k y)
  have hind_count : IndepFun (epochCount ℓ_nn) (fun ω i ↦ epochMark i ω) P := by
    have heq : epochCount ℓ_nn =
        TauCeti.Probability.renewalCountNat (fun n (x : ℕ → ℝ≥0) ↦ x n) ℓ_nn ∘
          fun ω n ↦ epochDelta n ω := by
      ext ω; rw [Function.comp_apply, epochCount_apply]
      exact TauCeti.Probability.renewalCountNat_comp (T := fun n (x : ℕ → ℝ≥0) ↦ x n)
        (fun ω : SystemSample ↦ fun n ↦ epochDelta n ω) ℓ_nn ω
    rw [heq]
    exact (indepFun_epochDelta_epochMark hlam hμ₁ hμ₂).comp
      (TauCeti.Probability.measurable_renewalCountNat measurable_pi_apply ℓ_nn) measurable_id
  have hterm_eq : ∀ k : ℕ,
      P ({ω | epochCount ℓ_nn ω = k} ∩ drainEvent r k y) =
        poissonMeasure (Λ.toNNReal * ℓ_nn) {k} * P (drainEvent r k y) := fun k ↦ by
    rw [drainEvent_eq_preimage,
      show {ω | epochCount ℓ_nn ω = k} = epochCount ℓ_nn ⁻¹' {k} from rfl,
      indepFun_iff_measure_inter_preimage_eq_mul.mp hind_count {k} (markDrainSet r k y)
        (measurableSet_singleton k) (measurableSet_markDrainSet r k y),
      ← Measure.map_apply (measurable_epochCount ℓ_nn) (measurableSet_singleton k),
      (hasLaw_epochCount hlam hμ₁ hμ₂ ℓ_nn).map_eq]
  have hprob_drain : ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-lam * ℓ)) ≤ P E_drain := by
    rw [hE_drain_eq, measure_iUnion hE_disj hE_meas]
    simp_rw [hterm_eq]
    have hbinom_le : ∀ k : ℕ,
        poissonMeasure (Λ.toNNReal * ℓ_nn) {k} *
            ENNReal.ofReal (binomDrain (min μ₁ μ₂ / Λ) (max μ₁ μ₂ / Λ) k (y.1 + y.2)) ≤
          poissonMeasure (Λ.toNNReal * ℓ_nn) {k} * P (drainEvent r k y) := fun k ↦ by
      refine mul_le_mul_right ?_ _
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal
        (binomDrain_le_measureReal_drainEvent hlam hμ₁ hμ₂ k y (y.1 + y.2) le_rfl)
    refine le_trans ?_ (tsum_le_tsum hbinom_le)
    rw [poisson_binomDrain_eq hlam hμ₁ hμ₂ hstab (y.1 + y.2),
      ENNReal.ofReal_mul (by norm_num), mul_comm (ENNReal.ofReal (1 / 2))]
    refine mul_le_mul_right ?_ _
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (poissonMeasure_real_Ici_ge_half_of_le hsum_y)
  have hP_inter : P (E_good ∩ E_drain) = P E_drain :=
    measure_congr ((ae_epochDelta_pos_and_tendsto hlam hμ₁ hμ₂).mono fun ω hω ↦
      ⟨And.right, fun hD ↦ ⟨hω, hD⟩⟩)
  rw [measureReal_def]
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top P E_hit)).mp
    (hprob_drain.trans (hP_inter ▸ measure_mono hsub))

private lemma mem_compactSetC_of_forall_notMem_boundarySetB {lam μ₁ μ₂ r : ℝ} (hr : 0 ≤ r)
    {y : ℕ × ℕ} (hy : y ∈ compactSetC lam μ₁ μ₂ r) (k : ℕ) (ω : SystemSample)
    (hB : ∀ m ≤ k, sedEpochChain r y m ω ∉ boundarySetB lam μ₁ μ₂ r) :
    sedEpochChain r y k ω ∈ compactSetC lam μ₁ μ₂ r := by
  induction k with
  | zero => simpa using hy
  | succ k ih =>
    have hCB := mem_compactSetC_union_boundarySetB_of_step hr
      (ih fun m hm ↦ hB m (Nat.le_succ_of_le hm))
      (stepDist_sedMarkStep_le_one r (sedEpochChain r y k ω) (epochMark k ω))
    have hnotB := hB (k + 1) le_rfl
    rw [sedEpochChain_succ] at hnotB ⊢
    exact hCB.resolve_right hnotB

private lemma measurableSet_gt_sedEntranceTime (r : ℝ) (y : ℕ × ℕ) (A : Set (ℕ × ℕ)) (t : ℝ≥0) :
    MeasurableSet {ω | (t : WithTop ℝ≥0) < sedEntranceTime r y A ω} := by
  have hle : MeasurableSet {ω | sedEntranceTime r y A ω ≤ (t : WithTop ℝ≥0)} :=
    (sedNaturalFiltration r y).le t _ (isStoppingTime_sedEntranceTime r y A t)
  rw [show {ω | (t : WithTop ℝ≥0) < sedEntranceTime r y A ω} =
      {ω | sedEntranceTime r y A ω ≤ (t : WithTop ℝ≥0)}ᶜ by
    ext ω; rw [mem_ofPred_eq, mem_compl_iff, mem_ofPred_eq, not_le]]
  exact hle.compl

private lemma geometric_tail_sedEntranceTime {lam μ₁ μ₂ r : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) (hstab : lam < μ₁ + μ₂) (hr : 0 < r) :
    let ℓ := hitStepEll lam μ₁ μ₂ r
    let ℓ_nn := ℓ.toNNReal
    let q := 1 - (1 / 2 : ℝ) * Real.exp (-lam * ℓ)
    ∀ (n : ℕ) {y : ℕ × ℕ}, y ∈ compactSetC lam μ₁ μ₂ r →
      (systemMeasure lam μ₁ μ₂).real
        {ω | (((n : ℝ≥0) * ℓ_nn) : WithTop ℝ≥0) <
          sedEntranceTime r y ({(0, 0)} ∪ boundarySetB lam μ₁ μ₂ r) ω} ≤ q ^ n := by
  intro ℓ ℓ_nn q n
  let P := systemMeasure lam μ₁ μ₂
  let C := compactSetC lam μ₁ μ₂ r
  let A : Set (ℕ × ℕ) := {(0, 0)} ∪ boundarySetB lam μ₁ μ₂ r
  have hℓ : 0 < ℓ := hitStepEll_pos hlam hμ₁ hμ₂ hstab
  have hq0 : 0 ≤ q := by
    have hexp : Real.exp (-lam * ℓ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hhalf : (1 / 2 : ℝ) * Real.exp (-lam * ℓ) ≤ 1 := by linarith
    dsimp only [q]; linarith
  have h1_bound : ∀ {y : ℕ × ℕ}, y ∈ C →
      P.real {ω | (ℓ_nn : WithTop ℝ≥0) < sedEntranceTime r y A ω} ≤ q := fun {y} hy ↦ by
    have hm : MeasurableSet {ω | sedEntranceTime r y A ω ≤ (ℓ_nn : WithTop ℝ≥0)} :=
      (sedNaturalFiltration r y).le ℓ_nn _ (isStoppingTime_sedEntranceTime r y A ℓ_nn)
    rw [show {ω | (ℓ_nn : WithTop ℝ≥0) < sedEntranceTime r y A ω} =
        {ω | sedEntranceTime r y A ω ≤ (ℓ_nn : WithTop ℝ≥0)}ᶜ by
          ext ω; rw [mem_ofPred_eq, mem_compl_iff, mem_ofPred_eq, not_le],
      probReal_compl_eq_one_sub hm]
    have h1 := one_horizon_drain_bound hlam hμ₁ hμ₂ hstab hr hy
    change (1 / 2 : ℝ) * Real.exp (-lam * ℓ) ≤
      P.real {ω | sedEntranceTime r y A ω ≤ (ℓ_nn : WithTop ℝ≥0)} at h1
    dsimp only [q]; linarith
  induction n with
  | zero =>
    intro y _
    simpa only [pow_zero] using measureReal_le_one
  | succ n ih =>
    intro y hy
    let sC : Finset (ℕ × ℕ) := (finite_compactSetC (lam := lam) (μ₁ := μ₁) (μ₂ := μ₂) hr).toFinset
    let E_pre : Set SystemSample := {ω | ∀ m ≤ epochCount ℓ_nn ω, sedEpochChain r y m ω ∉ A}
    let Y_s : SystemSample → ℕ × ℕ := fun ω ↦ sedEpochChain r y (epochCount ℓ_nn ω) ω
    let F_z : (ℕ × ℕ) → Set SystemSample := fun z ↦ E_pre ∩ {ω | Y_s ω = z}
    let T_n : (ℕ × ℕ) → Set SystemSample :=
      fun z ↦ {ω | (((n : ℝ≥0) * ℓ_nn) : WithTop ℝ≥0) < sedEntranceTime r z A ω}
    have hE_pre_f : MeasurableSet[continuousFiltration ℓ_nn] E_pre :=
      measurableSet_forall_le_epochCount_notMem_continuousFiltration r y A le_rfl
    have hYs_f : Measurable[continuousFiltration ℓ_nn] Y_s :=
      measurable_sedEpochChain_epochCount_continuousFiltration r y le_rfl
    have hFz_f : ∀ z, MeasurableSet[continuousFiltration ℓ_nn] (F_z z) :=
      fun z ↦ hE_pre_f.inter (hYs_f (measurableSet_singleton z))
    have hFz_m : ∀ z, MeasurableSet (F_z z) :=
      fun z ↦ (continuousFiltration.le ℓ_nn) _ (hFz_f z)
    have hTn_m : ∀ z, MeasurableSet (T_n z) :=
      fun z ↦ measurableSet_gt_sedEntranceTime r z A ((n : ℝ≥0) * ℓ_nn)
    have hFz_disj : PairwiseDisjoint (sC : Set (ℕ × ℕ)) F_z := fun z₁ _ z₂ _ hne ↦
      disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ hne ((h1 : Y_s _ = z₁).symm.trans h2)
    have hFT_disj : PairwiseDisjoint (sC : Set (ℕ × ℕ))
        (fun z ↦ F_z z ∩ restartSample ℓ_nn ⁻¹' T_n z) :=
      fun z₁ hz₁ z₂ hz₂ hne ↦ (hFz_disj hz₁ hz₂ hne).mono inter_subset_left inter_subset_left
    have hsub_ae : {ω | (((n + 1 : ℕ) : ℝ≥0) * ℓ_nn : WithTop ℝ≥0) <
        sedEntranceTime r y A ω} ∩
          {ω | (∀ k, 0 < epochDelta k ω) ∧ Tendsto (fun k ↦ epochTime k ω) atTop atTop} ⊆
        ⋃ z ∈ sC, (F_z z ∩ restartSample ℓ_nn ⁻¹' T_n z) := by
      rintro ω ⟨hlt, hpos, hω⟩
      have hℓ_le : (ℓ_nn : WithTop ℝ≥0) ≤
          (((n + 1 : ℕ) : ℝ≥0) : WithTop ℝ≥0) * (ℓ_nn : WithTop ℝ≥0) := by
        rw [← WithTop.coe_mul, WithTop.coe_le_coe]
        exact le_trans (one_mul _).symm.le
          (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
            (by positivity))
      have hlt_ℓ : (ℓ_nn : WithTop ℝ≥0) < sedEntranceTime r y A ω := hℓ_le.trans_lt hlt
      have hnotA : ∀ m ≤ epochCount ℓ_nn ω, sedEpochChain r y m ω ∉ A :=
        (lt_sedEntranceTime_iff r y A ℓ_nn hpos hω).mp hlt_ℓ
      have hYs_C : Y_s ω ∈ sC := by
        rw [Set.Finite.mem_toFinset]
        exact mem_compactSetC_of_forall_notMem_boundarySetB hr.le hy _ ω
          fun m hm hB ↦ hnotA m hm (Or.inr hB)
      have hdecomp := sedEntranceTime_eq_add_restartSample r y A ℓ_nn hω hlt_ℓ
      rw [sedQueueProcess_of_tendsto r y hω ℓ_nn] at hdecomp
      have hadd_nn : (((n + 1 : ℕ) : ℝ≥0) : WithTop ℝ≥0) * (ℓ_nn : WithTop ℝ≥0) =
          (ℓ_nn : WithTop ℝ≥0) + (((n : ℝ≥0) : WithTop ℝ≥0) * (ℓ_nn : WithTop ℝ≥0)) := by
        rw [← WithTop.coe_mul, ← WithTop.coe_mul, ← WithTop.coe_add]
        congr 1; push_cast; ring
      rw [mem_ofPred_eq, hdecomp, hadd_nn] at hlt
      have hlt_tail : (((n : ℝ≥0) * ℓ_nn) : WithTop ℝ≥0) <
          sedEntranceTime r (Y_s ω) A (restartSample ℓ_nn ω) := by
        cases hT : sedEntranceTime r (Y_s ω) A (restartSample ℓ_nn ω) with
        | top => exact WithTop.coe_lt_top _
        | coe u =>
          rw [hT, ← WithTop.coe_mul, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_lt_coe]
            at hlt
          rw [← WithTop.coe_mul, WithTop.coe_lt_coe]
          exact lt_of_add_lt_add_left hlt
      exact mem_iUnion₂.mpr ⟨Y_s ω, hYs_C, ⟨hnotA, rfl⟩, hlt_tail⟩
    have hP_lhs : P.real {ω | (((n + 1 : ℕ) : ℝ≥0) * ℓ_nn : WithTop ℝ≥0) <
          sedEntranceTime r y A ω} ≤
        ∑ z ∈ sC, P.real (F_z z ∩ restartSample ℓ_nn ⁻¹' T_n z) := by
      have hae : P {ω | (((n + 1 : ℕ) : ℝ≥0) * ℓ_nn : WithTop ℝ≥0) <
          sedEntranceTime r y A ω} =
          P ({ω | (((n + 1 : ℕ) : ℝ≥0) * ℓ_nn : WithTop ℝ≥0) < sedEntranceTime r y A ω} ∩
            {ω | (∀ k, 0 < epochDelta k ω) ∧ Tendsto (fun k ↦ epochTime k ω) atTop atTop}) :=
        measure_congr ((ae_epochDelta_pos_and_tendsto hlam hμ₁ hμ₂).mono fun ω hω ↦
          ⟨fun h ↦ ⟨h, hω⟩, And.left⟩)
      rw [measureReal_def, hae, ← measureReal_def]
      refine (measureReal_mono hsub_ae (measure_ne_top P _)).trans_eq ?_
      exact measureReal_biUnion_finset hFT_disj
        (fun z _ ↦ (hFz_m z).inter ((measurable_restartSample ℓ_nn) (hTn_m z)))
        fun _ _ ↦ measure_ne_top P _
    have hP_term : ∀ z ∈ sC,
        P.real (F_z z ∩ restartSample ℓ_nn ⁻¹' T_n z) ≤ P.real (F_z z) * q ^ n := fun z hz ↦ by
      have hfac := measure_inter_preimage_restartSample hlam hμ₁ hμ₂ ℓ_nn (hFz_f z) (hTn_m z)
      rw [measureReal_def, hfac, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
      exact mul_le_mul_of_nonneg_left (ih ((Set.Finite.mem_toFinset _).mp hz)) measureReal_nonneg
    have hsum_Fz : ∑ z ∈ sC, P.real (F_z z) ≤ q := by
      rw [← measureReal_biUnion_finset hFz_disj (fun z _ ↦ hFz_m z) fun _ _ ↦ measure_ne_top P _]
      have hsub_pre : (⋃ z ∈ sC, F_z z) ⊆ E_pre := by
        rintro ω hω; obtain ⟨z, -, hFz⟩ := mem_iUnion₂.mp hω; exact hFz.1
      have hE_pre_ae : P E_pre = P {ω | (ℓ_nn : WithTop ℝ≥0) < sedEntranceTime r y A ω} :=
        measure_congr ((ae_epochDelta_pos_and_tendsto hlam hμ₁ hμ₂).mono fun ω ⟨hpos, hω⟩ ↦
          (lt_sedEntranceTime_iff r y A ℓ_nn hpos hω).symm)
      calc
        P.real (⋃ z ∈ sC, F_z z) ≤ P.real E_pre := measureReal_mono hsub_pre (measure_ne_top P _)
        _ = P.real {ω | (ℓ_nn : WithTop ℝ≥0) < sedEntranceTime r y A ω} := by
          rw [measureReal_def, hE_pre_ae, ← measureReal_def]
        _ ≤ q := h1_bound hy
    calc
      P.real {ω | (((n + 1 : ℕ) : ℝ≥0) * ℓ_nn : WithTop ℝ≥0) < sedEntranceTime r y A ω}
          ≤ ∑ z ∈ sC, P.real (F_z z ∩ restartSample ℓ_nn ⁻¹' T_n z) := hP_lhs
      _ ≤ ∑ z ∈ sC, P.real (F_z z) * q ^ n := Finset.sum_le_sum hP_term
      _ = (∑ z ∈ sC, P.real (F_z z)) * q ^ n := (Finset.sum_mul _ _ _).symm
      _ ≤ q * q ^ n := mul_le_mul_of_nonneg_right hsum_Fz (pow_nonneg hq0 n)
      _ = q ^ (n + 1) := (pow_succ' q n).symm

/-! ### 3. Almost-sure finiteness, integrability, and explicit moment bounds -/

/-- Starting from any state $y \in \mathcal{C}_r$, the first entrance time into
$\{(0, 0)\} \cup \mathcal{B}_r$ is almost surely finite under $\lambda < \mu_1 + \mu_2$ and
$r > 0$. -/
theorem ae_sedEntranceTime_zero_union_boundarySetB_ne_top {lam μ₁ μ₂ r : ℝ}
    (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hstab : lam < μ₁ + μ₂) (hr : 0 < r)
    {y : ℕ × ℕ} (hy : y ∈ compactSetC lam μ₁ μ₂ r) :
    ∀ᵐ ω ∂(systemMeasure lam μ₁ μ₂),
      sedEntranceTime r y ({(0, 0)} ∪ boundarySetB lam μ₁ μ₂ r) ω ≠ ⊤ := by
  let P := systemMeasure lam μ₁ μ₂
  let A : Set (ℕ × ℕ) := {(0, 0)} ∪ boundarySetB lam μ₁ μ₂ r
  let ℓ := hitStepEll lam μ₁ μ₂ r
  let ℓ_nn := ℓ.toNNReal
  let q := 1 - (1 / 2 : ℝ) * Real.exp (-lam * ℓ)
  have hℓ : 0 < ℓ := hitStepEll_pos hlam hμ₁ hμ₂ hstab
  have hq0 : 0 ≤ q := by
    have : Real.exp (-lam * ℓ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hhalf : (1 / 2 : ℝ) * Real.exp (-lam * ℓ) ≤ 1 := by linarith
    dsimp only [q]; linarith
  have hq1 : q < 1 := by
    have : 0 < (1 / 2 : ℝ) * Real.exp (-lam * ℓ) := by positivity
    dsimp only [q]; linarith
  have htop_le : ∀ n : ℕ, P.real {ω | sedEntranceTime r y A ω = ⊤} ≤ q ^ n := fun n ↦
    (measureReal_mono (show {ω | sedEntranceTime r y A ω = ⊤} ⊆
        {ω | (((n : ℝ≥0) * ℓ_nn) : WithTop ℝ≥0) < sedEntranceTime r y A ω} from
      fun ω hω ↦ by
        rw [mem_ofPred_eq] at hω ⊢
        rw [hω]; exact WithTop.coe_lt_top _)).trans
      (geometric_tail_sedEntranceTime hlam hμ₁ hμ₂ hstab hr n hy)
  have hzero : P.real {ω | sedEntranceTime r y A ω = ⊤} = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1) (Filter.Eventually.of_forall htop_le))
      measureReal_nonneg
  have hP0 : P {ω | sedEntranceTime r y A ω = ⊤} = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top P _)).mp hzero
  exact ae_iff.mpr (by simpa only [ne_eq, not_not] using hP0)

private lemma sq_le_sum_range_two_mul_succ (N : ℕ) :
    (N : ℝ) ^ 2 ≤ ∑ n ∈ Finset.range N, 2 * ((n : ℝ) + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]; linarith

/-- Uniform first- and second-moment bounds on $T_{\mathbf{0} \cup \mathcal{B}_r}$ over
$\mathbf{y} \in \mathcal{C}_r$. -/
theorem lem_bnd_hit_0B {lam μ₁ μ₂ r : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) (hstab : lam < μ₁ + μ₂) (hr : 0 < r) {y : ℕ × ℕ}
    (hy : y ∈ compactSetC lam μ₁ μ₂ r) :
    let T0B : SystemSample → ℝ := fun ω ↦
      (((sedEntranceTime r y ({(0, 0)} ∪ boundarySetB lam μ₁ μ₂ r) ω).untopD 0 : ℝ≥0) : ℝ)
    (∀ᵐ ω ∂(systemMeasure lam μ₁ μ₂),
      sedEntranceTime r y ({(0, 0)} ∪ boundarySetB lam μ₁ μ₂ r) ω ≠ ⊤) ∧
    Integrable T0B (systemMeasure lam μ₁ μ₂) ∧
    Integrable (fun ω ↦ T0B ω ^ 2) (systemMeasure lam μ₁ μ₂) ∧
    (∫ ω, T0B ω ∂(systemMeasure lam μ₁ μ₂) ≤
      2 * hitStepEll lam μ₁ μ₂ r * Real.exp (lam * hitStepEll lam μ₁ μ₂ r)) ∧
    (∫ ω, T0B ω ^ 2 ∂(systemMeasure lam μ₁ μ₂) ≤
      8 * hitStepEll lam μ₁ μ₂ r ^ 2 * Real.exp (2 * lam * hitStepEll lam μ₁ μ₂ r)) := by
  intro T0B
  let P := systemMeasure lam μ₁ μ₂
  let A : Set (ℕ × ℕ) := {(0, 0)} ∪ boundarySetB lam μ₁ μ₂ r
  let ℓ := hitStepEll lam μ₁ μ₂ r
  let ℓ_nn := ℓ.toNNReal
  let δ := (1 / 2 : ℝ) * Real.exp (-lam * ℓ)
  let q := 1 - δ
  have hℓ : 0 < ℓ := hitStepEll_pos hlam hμ₁ hμ₂ hstab
  have hℓ_nn : (ℓ_nn : ℝ) = ℓ := Real.coe_toNNReal ℓ hℓ.le
  have hδ : 0 < δ := by positivity
  have hq0 : 0 ≤ q := by
    have : Real.exp (-lam * ℓ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hhalf : δ ≤ 1 := by dsimp only [δ]; linarith
    dsimp only [q]; linarith
  have hq1 : q < 1 := by dsimp only [q]; linarith
  have hq_norm : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hq0]
  have hae : ∀ᵐ ω ∂P, sedEntranceTime r y A ω ≠ ⊤ :=
    ae_sedEntranceTime_zero_union_boundarySetB_ne_top hlam hμ₁ hμ₂ hstab hr hy
  have hT_m : Measurable T0B := measurable_untopD_sedEntranceTime r y A
  let S : ℕ → Set SystemSample :=
    fun n ↦ {ω | (((n : ℝ≥0) * ℓ_nn) : WithTop ℝ≥0) < sedEntranceTime r y A ω}
  have hS_m : ∀ n, MeasurableSet (S n) :=
    fun n ↦ measurableSet_gt_sedEntranceTime r y A ((n : ℝ≥0) * ℓ_nn)
  let ind : ℕ → SystemSample → ℝ≥0∞ := fun n ω ↦ (S n).indicator (1 : SystemSample → ℝ≥0∞) ω
  have hind_m : ∀ n, Measurable (ind n) := fun n ↦ measurable_one.indicator (hS_m n)
  have htail : ∀ n, P (S n) ≤ ENNReal.ofReal (q ^ n) := fun n ↦ by
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (geometric_tail_sedEntranceTime hlam hμ₁ hμ₂ hstab hr n hy)
  have hind_iff : ∀ {ω} (hfin : sedEntranceTime r y A ω ≠ ⊤) (n : ℕ),
      ω ∈ S n ↔ n < ⌈T0B ω / ℓ⌉₊ := fun {ω} hfin n ↦ by
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hfin
    have hT_eq : T0B ω = (t : ℝ) := by dsimp only [T0B, A]; rw [← ht, WithTop.untopD_coe]
    rw [hT_eq, Nat.lt_ceil]
    change (((n : ℝ≥0) * ℓ_nn) : WithTop ℝ≥0) < sedEntranceTime r y A ω ↔ (n : ℝ) < (t : ℝ) / ℓ
    rw [← ht, ← WithTop.coe_mul, WithTop.coe_lt_coe, lt_div_iff₀ hℓ, ← hℓ_nn]
    exact_mod_cast Iff.rfl
  have hslice_bound : ∀ {X : SystemSample → ℝ} {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n)
      (hs : Summable fun n ↦ c n * q ^ n)
      (hpt : ∀ ω, sedEntranceTime r y A ω ≠ ⊤ →
        X ω ≤ ∑ n ∈ Finset.range ⌈T0B ω / ℓ⌉₊, c n),
      ∫⁻ ω, ENNReal.ofReal (X ω) ∂P ≤ ENNReal.ofReal (∑' n : ℕ, c n * q ^ n) := by
    intro X c hc hs hpt
    have hae_le : ∀ᵐ ω ∂P, ENNReal.ofReal (X ω) ≤
        ∑' n : ℕ, ENNReal.ofReal (c n) * ind n ω := by
      filter_upwards [hae] with ω hfin
      have hsum : (∑' n : ℕ, ENNReal.ofReal (c n) * ind n ω) =
          ∑ n ∈ Finset.range ⌈T0B ω / ℓ⌉₊, ENNReal.ofReal (c n) := by
        rw [tsum_eq_sum (s := Finset.range ⌈T0B ω / ℓ⌉₊)]
        · refine Finset.sum_congr rfl fun n hn ↦ ?_
          simp [ind, (hind_iff hfin n).mpr (Finset.mem_range.mp hn)]
        · intro n hn
          have hnS : ω ∉ S n := fun h ↦ hn (Finset.mem_range.mpr ((hind_iff hfin n).mp h))
          simp [ind, Set.indicator_of_notMem hnS]
      rw [hsum, ← ENNReal.ofReal_sum_of_nonneg fun n _ ↦ hc n]
      exact ENNReal.ofReal_le_ofReal (hpt ω hfin)
    calc
      ∫⁻ ω, ENNReal.ofReal (X ω) ∂P
          ≤ ∫⁻ ω, (∑' n : ℕ, ENNReal.ofReal (c n) * ind n ω) ∂P := lintegral_mono_ae hae_le
      _ = ∑' n : ℕ, ∫⁻ ω, ENNReal.ofReal (c n) * ind n ω ∂P :=
          lintegral_tsum fun n ↦ (hind_m n).const_mul _ |>.aemeasurable
      _ = ∑' n : ℕ, ENNReal.ofReal (c n) * P (S n) := by
          refine tsum_congr fun n ↦ ?_
          rw [lintegral_const_mul _ (hind_m n), lintegral_indicator_one (hS_m n)]
      _ ≤ ∑' n : ℕ, ENNReal.ofReal (c n * q ^ n) := by
          refine tsum_le_tsum fun n ↦ ?_
          rw [ENNReal.ofReal_mul (hc n)]
          exact mul_le_mul_right (htail n) _
      _ = ENNReal.ofReal (∑' n : ℕ, c n * q ^ n) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg (hc n) (pow_nonneg hq0 n)) hs).symm
  have h1_lint : ∫⁻ ω, ENNReal.ofReal (T0B ω) ∂P ≤
      ENNReal.ofReal (2 * ℓ * Real.exp (lam * ℓ)) := by
    have hsum_val : (∑' n : ℕ, ℓ * q ^ n) = 2 * ℓ * Real.exp (lam * ℓ) := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
      have h1q : 1 - q = δ := by dsimp only [q]; ring
      rw [h1q]; dsimp only [δ]; rw [neg_mul, Real.exp_neg]; field_simp
    refine (hslice_bound (fun _ ↦ hℓ.le)
      ((summable_geometric_of_norm_lt_one hq_norm).mul_left ℓ) fun ω _ ↦ ?_).trans_eq
      (congrArg ENNReal.ofReal hsum_val)
    simpa [Finset.sum_const, nsmul_eq_mul] using (div_le_iff₀ hℓ).mp (Nat.le_ceil (T0B ω / ℓ))
  have h2_lint : ∫⁻ ω, ENNReal.ofReal (T0B ω ^ 2) ∂P ≤
      ENNReal.ofReal (8 * ℓ ^ 2 * Real.exp (2 * lam * ℓ)) := by
    have hs1 : Summable (fun n : ℕ ↦ (n : ℝ) * q ^ n) :=
      summable_pow_mul_geometric_of_norm_lt_one 1 hq_norm |>.congr fun n ↦ by simp
    have hs0 : Summable (fun n : ℕ ↦ q ^ n) := summable_geometric_of_norm_lt_one hq_norm
    have hsum_val : (∑' n : ℕ, 2 * ((n : ℝ) + 1) * ℓ ^ 2 * q ^ n) =
        8 * ℓ ^ 2 * Real.exp (2 * lam * ℓ) := by
      rw [show (fun n : ℕ ↦ 2 * ((n : ℝ) + 1) * ℓ ^ 2 * q ^ n) =
          fun n : ℕ ↦ 2 * ℓ ^ 2 * ((n : ℝ) * q ^ n + q ^ n) from funext fun _ ↦ by ring,
        tsum_mul_left, hs1.tsum_add hs0, tsum_coe_mul_geometric_of_norm_lt_one hq_norm,
        tsum_geometric_of_lt_one hq0 hq1]
      have h1q : 1 - q = δ := by dsimp only [q]; ring
      have hcomb : q / δ ^ 2 + δ⁻¹ = δ⁻¹ ^ 2 := by
        have hq_eq : q = 1 - δ := rfl
        rw [hq_eq]; field_simp [hδ.ne']; ring
      have hexp2 : Real.exp (-lam * ℓ) ^ 2 = (Real.exp (2 * lam * ℓ))⁻¹ := by
        rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring
      rw [h1q, hcomb]
      dsimp only [δ]
      rw [inv_pow, mul_pow, hexp2, mul_inv, inv_inv]; ring
    refine (hslice_bound (fun n ↦ by positivity)
      (((hs1.add hs0).mul_left (2 * ℓ ^ 2)).congr fun n ↦ by ring) fun ω _ ↦ ?_).trans_eq
      (congrArg ENNReal.ofReal hsum_val)
    have hN_le : T0B ω ≤ (⌈T0B ω / ℓ⌉₊ : ℝ) * ℓ := (div_le_iff₀ hℓ).mp (Nat.le_ceil _)
    calc
      T0B ω ^ 2 ≤ ((⌈T0B ω / ℓ⌉₊ : ℝ) * ℓ) ^ 2 :=
        pow_le_pow_left₀ (NNReal.coe_nonneg _) hN_le 2
      _ = (⌈T0B ω / ℓ⌉₊ : ℝ) ^ 2 * ℓ ^ 2 := mul_pow _ _ _
      _ ≤ (∑ n ∈ Finset.range ⌈T0B ω / ℓ⌉₊, 2 * ((n : ℝ) + 1)) * ℓ ^ 2 :=
        mul_le_mul_of_nonneg_right (sq_le_sum_range_two_mul_succ _) (sq_nonneg ℓ)
      _ = ∑ n ∈ Finset.range ⌈T0B ω / ℓ⌉₊, 2 * ((n : ℝ) + 1) * ℓ ^ 2 := Finset.sum_mul _ _ _
  have h1_int : Integrable T0B P := ⟨hT_m.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦ NNReal.coe_nonneg _)]
    exact h1_lint.trans_lt ENNReal.ofReal_lt_top⟩
  have h2_int : Integrable (fun ω ↦ T0B ω ^ 2) P := ⟨(hT_m.pow_const 2).aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact h2_lint.trans_lt ENNReal.ofReal_lt_top⟩
  have h1_bound : ∫ ω, T0B ω ∂P ≤ 2 * ℓ * Real.exp (lam * ℓ) := by
    rw [← ofReal_integral_eq_lintegral_ofReal h1_int
      (Filter.Eventually.of_forall fun _ ↦ NNReal.coe_nonneg _)] at h1_lint
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1_lint
  have h2_bound : ∫ ω, T0B ω ^ 2 ∂P ≤ 8 * ℓ ^ 2 * Real.exp (2 * lam * ℓ) := by
    rw [← ofReal_integral_eq_lintegral_ofReal h2_int
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)] at h2_lint
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h2_lint
  exact ⟨hae, h1_int, h2_int, h1_bound, h2_bound⟩

end Papers.arxiv_2609_06881

end
