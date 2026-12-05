module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: David Miller and Rémi A. Chou,
"Secret Sharing with Additive Access Structures from Correlated Random Variables",
arXiv:2601.09640 (v1), https://arxiv.org/abs/2601.09640. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.SourceCoding

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# $L^1$ Variational Distance, Product Couplings, and Entropy Continuity Bounds

Foundational $L^1$ variational distance, independent product coupling, marginal contraction, and
Csiszár–Körner Shannon entropy and mutual information continuity bounds used in Section II and
Section IV-C (`\label{variational distance bound}`) of Miller and Chou (arXiv:2601.09640v1).

## Main declarations

- `pmfVariationalDist`, `pmfVariationalDist_def`, `pmfVariationalDist_self`,
  `pmfVariationalDist_comm`, `pmfVariationalDist_nonneg`, `pmfVariationalDist_triangle`,
  `pmfVariationalDist_le_two`, `pmfVariationalDist_eq_zero_iff`, `pmfVariationalDist_map_le`,
  `pmfVariationalDist_map_equiv`.
- `toReal_pmf_prod_apply`, `pmf_prod_map_fst`, `pmf_prod_map_snd`, `toMeasure_pmf_prod`,
  `pmf_prod_uniformFintype`, `pmfVariationalDist_prod_right`, `pmfVariationalDist_prod_left`.
- `pmfVariationalDist_marginal_fst_snd_le`, `pmfVariationalDist_marginal_snd_fst_le`,
  `pmfVariationalDist_reordered_le_three_mul`.
- `abs_negMulLog_sub_le`, `abs_pmfShannonEntropyReal_sub_le`,
  `abs_shannonEntropyReal_toMeasure_sub_le`, `pmfShannonEntropyReal_uniformFintype`,
  `log_card_sub_pmfShannonEntropyReal_le`, `pmfShannonEntropyReal_prod`,
  `shannonEntropyReal_toMeasure_prod`, `toReal_mutualInfoRV_le_of_pmfVariationalDist`.

## Source correspondence

In `main.tex`:
- Section II notation (line 118): `pmfVariationalDist`.
- Section IV-C (`\label{variational distance bound}`, lines 917–965):
  `pmfVariationalDist_marginal_fst_snd_le`, `pmfVariationalDist_marginal_snd_fst_le`,
  `pmfVariationalDist_reordered_le_three_mul`, `abs_negMulLog_sub_le`,
  `abs_pmfShannonEntropyReal_sub_le`, `log_card_sub_pmfShannonEntropyReal_le`,
  `toReal_mutualInfoRV_le_of_pmfVariationalDist`.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2601_09640
open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set InformationTheory

section VariationalDistance
variable {α β : Type*}

/-- $L^1$ variational distance $\mathbb{V}(p, q) = \sum_{x \in \alpha} |p(x) - q(x)|$ between two
probability mass functions $p, q$ on a finite alphabet $\alpha$. -/
def pmfVariationalDist [Fintype α] (p q : PMF α) : ℝ :=
  ∑ x : α, |(p x).toReal - (q x).toReal|

/-- Definitional unfolding of `pmfVariationalDist`. -/
lemma pmfVariationalDist_def [Fintype α] (p q : PMF α) :
    pmfVariationalDist p q = ∑ x : α, |(p x).toReal - (q x).toReal| := rfl

/-- The variational distance from any `p : PMF α` to itself is zero. -/
@[simp, grind =] theorem pmfVariationalDist_self [Fintype α] (p : PMF α) :
    pmfVariationalDist p p = 0 := by simp [pmfVariationalDist_def]

/-- Symmetry of $L^1$ variational distance: $\mathbb{V}(p, q) = \mathbb{V}(q, p)$. -/
theorem pmfVariationalDist_comm [Fintype α] (p q : PMF α) :
    pmfVariationalDist p q = pmfVariationalDist q p := by
  rw [pmfVariationalDist_def, pmfVariationalDist_def]
  exact Finset.sum_congr rfl fun _ _ ↦ abs_sub_comm _ _

/-- $L^1$ variational distance is nonnegative. -/
theorem pmfVariationalDist_nonneg [Fintype α] (p q : PMF α) : 0 ≤ pmfVariationalDist p q :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Triangle inequality for $L^1$ variational distance:
$\mathbb{V}(p, r) \le \mathbb{V}(p, q) + \mathbb{V}(q, r)$. -/
theorem pmfVariationalDist_triangle [Fintype α] (p q r : PMF α) :
    pmfVariationalDist p r ≤ pmfVariationalDist p q + pmfVariationalDist q r := by
  rw [pmfVariationalDist_def, pmfVariationalDist_def, pmfVariationalDist_def,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x _ ↦ abs_sub_le (p x).toReal (q x).toReal (r x).toReal

/-- $L^1$ variational distance between two probability mass functions is at most $2$. -/
theorem pmfVariationalDist_le_two [Fintype α] (p q : PMF α) : pmfVariationalDist p q ≤ 2 := by
  rw [pmfVariationalDist_def]
  calc ∑ x : α, |(p x).toReal - (q x).toReal|
      ≤ ∑ x : α, ((p x).toReal + (q x).toReal) := Finset.sum_le_sum fun x _ ↦ by
        have hp : 0 ≤ (p x).toReal := ENNReal.toReal_nonneg
        have hq : 0 ≤ (q x).toReal := ENNReal.toReal_nonneg
        exact abs_le.2 ⟨by linarith, by linarith⟩
    _ = (∑ x : α, (p x).toReal) + ∑ x : α, (q x).toReal := Finset.sum_add_distrib
    _ = 2 := by rw [p.sum_toReal_eq_one, q.sum_toReal_eq_one]; norm_num

/-- $\mathbb{V}(p, q) = 0$ if and only if $p = q$. -/
@[simp, grind =] theorem pmfVariationalDist_eq_zero_iff [Fintype α] (p q : PMF α) :
    pmfVariationalDist p q = 0 ↔ p = q := by
  rw [pmfVariationalDist_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)]
  refine ⟨fun h ↦ PMF.ext fun x ↦ ?_, fun h x _ ↦ by simp [h]⟩
  have hx := sub_eq_zero.1 (abs_eq_zero.1 (h x (Finset.mem_univ x)))
  exact (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top x) (q.apply_ne_top x)).1 hx

private lemma toReal_pmf_map_eq_sum_filter [Fintype α] [DecidableEq β] (f : α → β)
    (p : PMF α) (y : β) : (p.map f y).toReal = ∑ x with f x = y, (p x).toReal := by
  have hmap : p.map f y = ∑ x with f x = y, p x := by
    rw [PMF.map_apply, tsum_fintype, Finset.sum_filter]
    exact Finset.sum_congr rfl fun x _ ↦ by
      by_cases hfx : f x = y <;> [simp [hfx]; simp [hfx, Ne.symm hfx]]
  rw [hmap, ENNReal.toReal_sum fun x _ ↦ p.apply_ne_top x]

/-- **Data-processing / pushforward contraction for $L^1$ variational distance**:
for any map $f : \alpha \to \beta$ between finite types,
$\mathbb{V}(f_\# p, f_\# q) \le \mathbb{V}(p, q)$. -/
theorem pmfVariationalDist_map_le [Fintype α] [Fintype β] (f : α → β) (p q : PMF α) :
    pmfVariationalDist (p.map f) (q.map f) ≤ pmfVariationalDist p q := by
  classical
  rw [pmfVariationalDist_def, pmfVariationalDist_def,
    ← Finset.sum_fiberwise_of_maps_to (g := f) (fun x _ ↦ Finset.mem_univ (f x))]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  rw [toReal_pmf_map_eq_sum_filter, toReal_pmf_map_eq_sum_filter, ← Finset.sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs _ _

/-- Variational distance is invariant under pushforward along an equivalence
$e : \alpha \simeq \beta$. -/
@[simp] theorem pmfVariationalDist_map_equiv [Fintype α] [Fintype β] (e : α ≃ β) (p q : PMF α) :
    pmfVariationalDist (p.map e) (q.map e) = pmfVariationalDist p q := by
  refine le_antisymm (pmfVariationalDist_map_le e p q) ?_
  have hp : (p.map e).map e.symm = p := by
    rw [PMF.map_comp]
    exact (congrArg (fun g ↦ p.map g) (funext e.symm_apply_apply)).trans (PMF.map_id p)
  have hq : (q.map e).map e.symm = q := by
    rw [PMF.map_comp]
    exact (congrArg (fun g ↦ q.map g) (funext e.symm_apply_apply)).trans (PMF.map_id q)
  simpa [hp, hq] using pmfVariationalDist_map_le e.symm (p.map e) (q.map e)

/-- Real-valued pointwise evaluation of `p.prod q`. -/
lemma toReal_pmf_prod_apply (p : PMF α) (q : PMF β) (x : α × β) :
    (p.prod q x).toReal = (p x.1).toReal * (q x.2).toReal := by
  rw [PMF.prod_apply, ENNReal.toReal_mul]

/-- The first marginal of `p.prod q` is `p`. -/
theorem pmf_prod_map_fst (p : PMF α) (q : PMF β) :
    (p.prod q).map Prod.fst = p := by
  ext a
  classical
  rw [PMF.map_apply, tsum_prod', tsum_eq_single a]
  · simp [ENNReal.tsum_mul_left, q.tsum_coe]
  · intro a' ha'; simp [Ne.symm ha']

/-- The second marginal of `p.prod q` is `q`. -/
theorem pmf_prod_map_snd (p : PMF α) (q : PMF β) :
    (p.prod q).map Prod.snd = q := by
  ext b
  classical
  rw [PMF.map_apply, tsum_prod', tsum_comm, tsum_eq_single b]
  · simp [ENNReal.tsum_mul_right, p.tsum_coe]
  · intro b' hb'; simp [Ne.symm hb']

/-- On finite measurable singleton spaces,
`(p.prod q).toMeasure = p.toMeasure.prod q.toMeasure`. -/
theorem toMeasure_pmf_prod [Finite α] [Finite β] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] [MeasurableSingletonClass β]
    (p : PMF α) (q : PMF β) :
    (p.prod q).toMeasure = p.toMeasure.prod q.toMeasure := by
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype β := Fintype.ofFinite β
  rw [← (p.toMeasure.prod q.toMeasure).toPMF_toMeasure, PMF.toMeasure_inj]
  ext ⟨a, b⟩
  rw [PMF.prod_apply, Measure.toPMF_apply, ← Set.singleton_prod_singleton, Measure.prod_prod,
    p.toMeasure_apply_singleton a (measurableSet_singleton a),
    q.toMeasure_apply_singleton b (measurableSet_singleton b)]

/-- The product of uniform probability mass functions on finite nonempty types $\alpha$ and $\beta$
is the uniform probability mass function on $\alpha \times \beta$. -/
theorem pmf_prod_uniformFintype (α β : Type*) [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] :
    (PMF.uniformFintype α).prod (PMF.uniformFintype β) = PMF.uniformFintype (α × β) := by
  ext ⟨a, b⟩
  rw [PMF.prod_apply, PMF.uniformFintype_apply, PMF.uniformFintype_apply,
    PMF.uniformFintype_apply, Fintype.card_prod, Nat.cast_mul,
    ENNReal.mul_inv (.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (.inl (ENNReal.natCast_ne_top _))]

/-- Variational distance between product distributions with a common second factor:
$\mathbb{V}(p_1 \otimes q, p_2 \otimes q) = \mathbb{V}(p_1, p_2)$. -/
theorem pmfVariationalDist_prod_right [Fintype α] [Fintype β]
    (p₁ p₂ : PMF α) (q : PMF β) :
    pmfVariationalDist (p₁.prod q) (p₂.prod q) = pmfVariationalDist p₁ p₂ := by
  have hq1 : ∑ b : β, (q b).toReal = 1 := q.sum_toReal_eq_one
  rw [pmfVariationalDist_def, pmfVariationalDist_def, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hterm : ∀ b : β, |(p₁.prod q (a, b)).toReal - (p₂.prod q (a, b)).toReal| =
      |(p₁ a).toReal - (p₂ a).toReal| * (q b).toReal := fun b ↦ by
    rw [toReal_pmf_prod_apply, toReal_pmf_prod_apply, ← sub_mul, abs_mul,
      abs_of_nonneg ENNReal.toReal_nonneg]
  simp_rw [hterm, ← Finset.mul_sum, hq1, mul_one]

/-- Variational distance between product distributions with a common first factor:
$\mathbb{V}(p \otimes q_1, p \otimes q_2) = \mathbb{V}(q_1, q_2)$. -/
theorem pmfVariationalDist_prod_left [Fintype α] [Fintype β]
    (p : PMF α) (q₁ q₂ : PMF β) :
    pmfVariationalDist (p.prod q₁) (p.prod q₂) = pmfVariationalDist q₁ q₂ := by
  have hp1 : ∑ a : α, (p a).toReal = 1 := p.sum_toReal_eq_one
  rw [pmfVariationalDist_def, pmfVariationalDist_def, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hterm : ∀ a : α, |(p.prod q₁ (a, b)).toReal - (p.prod q₂ (a, b)).toReal| =
      (p a).toReal * |(q₁ b).toReal - (q₂ b).toReal| := fun a ↦ by
    rw [toReal_pmf_prod_apply, toReal_pmf_prod_apply, ← mul_sub, abs_mul,
      abs_of_nonneg ENNReal.toReal_nonneg]
  simp_rw [hterm, ← Finset.sum_mul, hp1, one_mul]

private lemma pmf_prod_map_fst_comp {γ : Type*} (p : PMF α) (q : PMF β) (f : α → γ) :
    (p.prod q).map (fun x ↦ (f x.1, x.2)) = (p.map f).prod q := by
  ext ⟨c, b⟩
  classical
  rw [PMF.prod_apply, PMF.map_apply, PMF.map_apply, tsum_prod', tsum_comm,
    tsum_eq_single b]
  · simp only [Prod.mk.injEq, and_true, PMF.prod_apply]
    rw [← ENNReal.tsum_mul_right]
    refine tsum_congr fun a ↦ ?_
    by_cases ha : c = f a <;> simp [ha]
  · intro b' hb'; simp [Ne.symm hb']

/-- **Section IV-C marginal variational distance bound for $(M, U)$**:
for any joint distribution $p \in \mathrm{PMF}((M \times S) \times U)$,
$\mathbb{V}(p_{M U}, p_M^{\mathrm{unif}} p_U) \le
\mathbb{V}(p_{M S U}, p_{M S}^{\mathrm{unif}} p_U)$. -/
theorem pmfVariationalDist_marginal_fst_snd_le {M S U : Type*}
    [Fintype M] [Nonempty M] [Fintype S] [Nonempty S] [Fintype U]
    (p : PMF ((M × S) × U)) :
    pmfVariationalDist (p.map fun x ↦ (x.1.1, x.2))
      ((PMF.uniformFintype M).prod (p.map Prod.snd)) ≤
      pmfVariationalDist p ((PMF.uniformFintype (M × S)).prod (p.map Prod.snd)) := by
  have hmap : ((PMF.uniformFintype (M × S)).prod (p.map Prod.snd)).map
      (fun x : (M × S) × U ↦ (x.1.1, x.2)) =
      (PMF.uniformFintype M).prod (p.map Prod.snd) := by
    rw [pmf_prod_map_fst_comp, ← pmf_prod_uniformFintype M S, pmf_prod_map_fst]
  rw [← hmap]
  exact pmfVariationalDist_map_le (fun x : (M × S) × U ↦ (x.1.1, x.2)) p
    ((PMF.uniformFintype (M × S)).prod (p.map Prod.snd))

/-- **Section IV-C marginal variational distance bound for $S$**:
for any joint distribution $p \in \mathrm{PMF}((M \times S) \times U)$,
$\mathbb{V}(p_S, p_S^{\mathrm{unif}}) \le
\mathbb{V}(p_{M S U}, p_{M S}^{\mathrm{unif}} p_U)$. -/
theorem pmfVariationalDist_marginal_snd_fst_le {M S U : Type*}
    [Fintype M] [Nonempty M] [Fintype S] [Nonempty S] [Fintype U]
    (p : PMF ((M × S) × U)) :
    pmfVariationalDist (p.map fun x ↦ x.1.2) (PMF.uniformFintype S) ≤
      pmfVariationalDist p ((PMF.uniformFintype (M × S)).prod (p.map Prod.snd)) := by
  have hmap : ((PMF.uniformFintype (M × S)).prod (p.map Prod.snd)).map
      (fun x : (M × S) × U ↦ x.1.2) = PMF.uniformFintype S := by
    have hcomp : (fun x : (M × S) × U ↦ x.1.2) = Prod.snd ∘ Prod.fst := rfl
    rw [hcomp, ← PMF.map_comp, pmf_prod_map_fst, ← pmf_prod_uniformFintype M S, pmf_prod_map_snd]
  rw [← hmap]
  exact pmfVariationalDist_map_le (fun x : (M × S) × U ↦ x.1.2) p
    ((PMF.uniformFintype (M × S)).prod (p.map Prod.snd))

/-- **Section IV-C variational distance triangle-inequality bound**
(`\label{variational distance bound}` in Miller–Chou, arXiv:2601.09640):
for any joint distribution $p \in \mathrm{PMF}((M \times S) \times U)$, the variational distance
between the reordered joint distribution $p_{S, M U}$ and the product of its marginals
$p_S \otimes p_{M U}$ satisfies
$\mathbb{V}(p_{S, M U}, p_S \otimes p_{M U}) \le
3\,\mathbb{V}(p_{M S U}, p_{M S}^{\mathrm{unif}} \otimes p_U)$. -/
theorem pmfVariationalDist_reordered_le_three_mul {M S U : Type*}
    [Fintype M] [Nonempty M] [Fintype S] [Nonempty S] [Fintype U]
    (p : PMF ((M × S) × U)) :
    pmfVariationalDist (p.map fun x ↦ (x.1.2, (x.1.1, x.2)))
      ((p.map fun x ↦ x.1.2).prod (p.map fun x ↦ (x.1.1, x.2))) ≤
      3 * pmfVariationalDist p ((PMF.uniformFintype (M × S)).prod (p.map Prod.snd)) := by
  let reord : (M × S) × U → S × (M × U) := fun x ↦ (x.1.2, (x.1.1, x.2))
  let p_S : PMF S := p.map fun x ↦ x.1.2
  let p_MU : PMF (M × U) := p.map fun x ↦ (x.1.1, x.2)
  let p_U : PMF U := p.map Prod.snd
  let unif_M : PMF M := PMF.uniformFintype M
  let unif_S : PMF S := PMF.uniformFintype S
  let unif_MS : PMF (M × S) := PMF.uniformFintype (M × S)
  have hreord_unif : (unif_MS.prod p_U).map reord =
      unif_S.prod (unif_M.prod p_U) := by
    ext ⟨s, m, u⟩
    classical
    rw [PMF.map_apply, tsum_eq_single ((m, s), u)]
    · dsimp only [reord, unif_MS, unif_M, unif_S]
      rw [ite_eq_left rfl, PMF.prod_apply, PMF.prod_apply, PMF.prod_apply,
        ← pmf_prod_uniformFintype M S, PMF.prod_apply]
      ring
    · rintro ⟨⟨m', s'⟩, u'⟩ hne
      have hne' : (s, (m, u)) ≠ reord ((m', s'), u') := fun h ↦ by
        dsimp only [reord] at h
        obtain ⟨rfl, hmu⟩ := Prod.mk.injEq .. ▸ h
        obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hmu
        exact hne rfl
      exact ite_eq_right hne'
  have h1 : pmfVariationalDist (p.map reord) ((unif_MS.prod p_U).map reord) ≤
      pmfVariationalDist p (unif_MS.prod p_U) :=
    pmfVariationalDist_map_le reord p (unif_MS.prod p_U)
  have h2 : pmfVariationalDist ((unif_MS.prod p_U).map reord) (unif_S.prod p_MU) ≤
      pmfVariationalDist p (unif_MS.prod p_U) := by
    rw [hreord_unif, pmfVariationalDist_prod_left, pmfVariationalDist_comm]
    exact pmfVariationalDist_marginal_fst_snd_le p
  have h3 : pmfVariationalDist (unif_S.prod p_MU) (p_S.prod p_MU) ≤
      pmfVariationalDist p (unif_MS.prod p_U) := by
    rw [pmfVariationalDist_prod_right, pmfVariationalDist_comm]
    exact pmfVariationalDist_marginal_snd_fst_le p
  have htri1 := pmfVariationalDist_triangle (p.map reord)
    ((unif_MS.prod p_U).map reord) (p_S.prod p_MU)
  have htri2 := pmfVariationalDist_triangle ((unif_MS.prod p_U).map reord)
    (unif_S.prod p_MU) (p_S.prod p_MU)
  linarith

private lemma negMulLog_sub_le_of_le {a b : ℝ} (hb₀ : 0 ≤ b) (hba : b ≤ a) (ha₁ : a ≤ 1) :
    |Real.negMulLog a - Real.negMulLog b| ≤ Real.negMulLog (a - b) + (a - b) := by
  have hab_nn : 0 ≤ a - b := sub_nonneg.2 hba
  have hab_le1 : a - b ≤ 1 := by linarith
  have hneg_nn : 0 ≤ Real.negMulLog (a - b) := Real.negMulLog_nonneg hab_nn hab_le1
  have hupper : Real.negMulLog a - Real.negMulLog b ≤ Real.negMulLog (a - b) := by
    rcases eq_or_lt_of_le hb₀ with rfl | hb_pos
    · simp
    rcases eq_or_lt_of_le hab_nn with hdiff0 | hdiff_pos
    · have hab : a = b := by linarith
      subst hab; simp
    · have ha_pos : 0 < a := by linarith
      have hlog_b : Real.log b ≤ Real.log a := Real.log_le_log hb_pos hba
      have hlog_d : Real.log (a - b) ≤ Real.log a :=
        Real.log_le_log hdiff_pos (sub_le_self a hb₀)
      have hid : Real.negMulLog b + Real.negMulLog (a - b) - Real.negMulLog a =
          b * (Real.log a - Real.log b) + (a - b) * (Real.log a - Real.log (a - b)) := by
        simp only [Real.negMulLog_def]; ring
      nlinarith
  have hlower : Real.negMulLog b - Real.negMulLog a ≤ a - b := by
    rcases eq_or_lt_of_le hb₀ with rfl | hb_pos
    · simp only [Real.negMulLog_zero, zero_sub, sub_zero]
      linarith [Real.negMulLog_nonneg (hb₀.trans hba) ha₁]
    · have ha_pos : 0 < a := lt_of_lt_of_le hb_pos hba
      have hlog_a : Real.log a ≤ 0 := Real.log_nonpos ha_pos.le ha₁
      have hlog_div : Real.log (a / b) ≤ a / b - 1 :=
        Real.log_le_sub_one_of_pos (div_pos ha_pos hb_pos)
      have hmul_div : b * Real.log (a / b) ≤ a - b := by
        calc b * Real.log (a / b) ≤ b * (a / b - 1) :=
              mul_le_mul_of_nonneg_left hlog_div hb_pos.le
          _ = a - b := by field_simp [hb_pos.ne']
      have hid : Real.negMulLog b - Real.negMulLog a =
          (a - b) * Real.log a + b * Real.log (a / b) := by
        simp only [Real.negMulLog_def, Real.log_div ha_pos.ne' hb_pos.ne']; ring
      nlinarith
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **Pointwise continuity bound for `Real.negMulLog` on $[0, 1]$**:
for all $a, b \in [0, 1]$,
$|{-a \log a} - ({-b \log b})| \le {-|a - b| \log |a - b|} + |a - b|$. -/
theorem abs_negMulLog_sub_le {a b : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1)
    (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1) :
    |Real.negMulLog a - Real.negMulLog b| ≤ Real.negMulLog |a - b| + |a - b| := by
  rcases le_total b a with hba | hab
  · rw [abs_of_nonneg (sub_nonneg.2 hba)]; exact negMulLog_sub_le_of_le hb₀ hba ha₁
  · rw [abs_sub_comm (Real.negMulLog a), abs_sub_comm a b, abs_of_nonneg (sub_nonneg.2 hab)]
    exact negMulLog_sub_le_of_le ha₀ hab hb₁

/-- **Csiszár–Körner Shannon entropy continuity bound from $L^1$ variational distance**:
for any finite nonempty alphabet $\alpha$ and $p, q \in \mathrm{PMF}(\alpha)$,
$|H_{\mathbb{R}}(p) - H_{\mathbb{R}}(q)| \le
\mathbb{V}(p, q) \log |\alpha| + \mathrm{negMulLog}(\mathbb{V}(p, q)) + \mathbb{V}(p, q)$. -/
theorem abs_pmfShannonEntropyReal_sub_le [Fintype α] [Nonempty α] (p q : PMF α) :
    |pmfShannonEntropyReal p - pmfShannonEntropyReal q| ≤
      pmfVariationalDist p q * Real.log (Fintype.card α : ℝ) +
        Real.negMulLog (pmfVariationalDist p q) + pmfVariationalDist p q := by
  let N : ℝ := (Fintype.card α : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.2 Fintype.card_pos
  let d : α → ℝ := fun x ↦ |(p x).toReal - (q x).toReal|
  have h1 : |pmfShannonEntropyReal p - pmfShannonEntropyReal q| ≤
      (∑ x : α, Real.negMulLog (d x)) + pmfVariationalDist p q := by
    rw [pmfShannonEntropyReal_def, pmfShannonEntropyReal_def, ← Finset.sum_sub_distrib]
    calc |∑ x : α, (Real.negMulLog (p x).toReal - Real.negMulLog (q x).toReal)|
        ≤ ∑ x : α, |Real.negMulLog (p x).toReal - Real.negMulLog (q x).toReal| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x : α, (Real.negMulLog (d x) + d x) := Finset.sum_le_sum fun x _ ↦
          abs_negMulLog_sub_le ENNReal.toReal_nonneg
            (ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one x))
            ENNReal.toReal_nonneg
            (ENNReal.toReal_mono ENNReal.one_ne_top (q.coe_le_one x))
      _ = (∑ x : α, Real.negMulLog (d x)) + pmfVariationalDist p q := by
          rw [Finset.sum_add_distrib, pmfVariationalDist_def]
  have hw_sum : ∑ _ : α, N⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hN_pos.ne']
  have hjensen := Real.concaveOn_negMulLog.le_map_sum
    (t := Finset.univ) (w := fun _ : α ↦ N⁻¹) (p := d)
    (fun _ _ ↦ inv_nonneg.2 hN_pos.le) hw_sum (fun x _ ↦ Set.mem_Ici.2 (abs_nonneg _))
  have hV : ∑ x : α, d x = pmfVariationalDist p q := rfl
  simp only [smul_eq_mul, ← Finset.mul_sum, hV] at hjensen
  have hN_neg : Real.negMulLog N⁻¹ = N⁻¹ * Real.log N := by
    change -N⁻¹ * Real.log N⁻¹ = N⁻¹ * Real.log N; rw [Real.log_inv]; ring
  have hmul := mul_le_mul_of_nonneg_left hjensen hN_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ hN_pos.ne', one_mul, Real.negMulLog_mul, hN_neg] at hmul
  have hrhs : N * (N⁻¹ * Real.negMulLog (pmfVariationalDist p q) +
      pmfVariationalDist p q * (N⁻¹ * Real.log N)) =
      pmfVariationalDist p q * Real.log N + Real.negMulLog (pmfVariationalDist p q) := by
    field_simp [hN_pos.ne']; ring
  linarith

/-- Measure-form Csiszár–Körner Shannon entropy continuity bound from $L^1$ variational distance. -/
theorem abs_shannonEntropyReal_toMeasure_sub_le [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (p q : PMF α) :
    |shannonEntropyReal p.toMeasure - shannonEntropyReal q.toMeasure| ≤
      pmfVariationalDist p q * Real.log (Fintype.card α : ℝ) +
        Real.negMulLog (pmfVariationalDist p q) + pmfVariationalDist p q := by
  rw [shannonEntropyReal_toMeasure, shannonEntropyReal_toMeasure]
  exact abs_pmfShannonEntropyReal_sub_le p q

/-- Real-valued Shannon entropy of `PMF.uniformFintype α` equals `Real.log (Fintype.card α)`. -/
@[scoped simp, scoped grind =] theorem pmfShannonEntropyReal_uniformFintype (α : Type*)
    [Fintype α] [Nonempty α] :
    pmfShannonEntropyReal (PMF.uniformFintype α) = Real.log (Fintype.card α : ℝ) :=
  (pmfShannonEntropyReal_eq_log_card_iff _).2 rfl

/-- **Secret uniformity deficit bound from variational distance to uniform**
(Section IV-C, line 964 of Miller–Chou, arXiv:2601.09640):
for any finite nonempty alphabet $\alpha$ and $p \in \mathrm{PMF}(\alpha)$,
$\log |\alpha| - H_{\mathbb{R}}(p) \le
\mathbb{V}(p, p^{\mathrm{unif}}) \log |\alpha| +
\mathrm{negMulLog}(\mathbb{V}(p, p^{\mathrm{unif}})) + \mathbb{V}(p, p^{\mathrm{unif}})$. -/
theorem log_card_sub_pmfShannonEntropyReal_le [Fintype α] [Nonempty α] (p : PMF α) :
    Real.log (Fintype.card α : ℝ) - pmfShannonEntropyReal p ≤
      pmfVariationalDist p (PMF.uniformFintype α) * Real.log (Fintype.card α : ℝ) +
        Real.negMulLog (pmfVariationalDist p (PMF.uniformFintype α)) +
        pmfVariationalDist p (PMF.uniformFintype α) := by
  have hle : Real.log (Fintype.card α : ℝ) - pmfShannonEntropyReal p ≤
      |pmfShannonEntropyReal p - pmfShannonEntropyReal (PMF.uniformFintype α)| := by
    rw [pmfShannonEntropyReal_uniformFintype, abs_sub_comm]; exact le_abs_self _
  exact hle.trans (abs_pmfShannonEntropyReal_sub_le p (PMF.uniformFintype α))

/-- Real-valued Shannon entropy of an independent product `p.prod q` is additive:
$H_{\mathbb{R}}(p \otimes q) = H_{\mathbb{R}}(p) + H_{\mathbb{R}}(q)$. -/
theorem pmfShannonEntropyReal_prod [Fintype α] [Fintype β]
    (p : PMF α) (q : PMF β) :
    pmfShannonEntropyReal (p.prod q) =
      pmfShannonEntropyReal p + pmfShannonEntropyReal q := by
  have hp1 : ∑ a : α, (p a).toReal = 1 := p.sum_toReal_eq_one
  have hq1 : ∑ b : β, (q b).toReal = 1 := q.sum_toReal_eq_one
  have hterm : ∀ (a : α) (b : β), Real.negMulLog (p.prod q (a, b)).toReal =
      (q b).toReal * Real.negMulLog (p a).toReal +
        (p a).toReal * Real.negMulLog (q b).toReal := fun a b ↦ by
    rw [toReal_pmf_prod_apply, Real.negMulLog_mul]
  rw [pmfShannonEntropyReal_def, pmfShannonEntropyReal_def, pmfShannonEntropyReal_def,
    Fintype.sum_prod_type]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    ← Finset.sum_mul, hp1, hq1, one_mul]

/-- Real-valued measure Shannon entropy of `(p.prod q).toMeasure` is additive. -/
theorem shannonEntropyReal_toMeasure_prod [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (p : PMF α) (q : PMF β) :
    shannonEntropyReal (p.prod q).toMeasure =
      shannonEntropyReal p.toMeasure + shannonEntropyReal q.toMeasure := by
  rw [shannonEntropyReal_toMeasure, shannonEntropyReal_toMeasure,
    shannonEntropyReal_toMeasure, pmfShannonEntropyReal_prod]

/-- **Mutual information upper bound via variational distance to product of marginals**
(Section IV-C, lines 962–963 of Miller–Chou, arXiv:2601.09640):
for measurable random variables $U : \Omega \to \alpha$ and $V : \Omega \to \beta$ under
$P = r.\mathrm{toMeasure}$,
$(I_P(U; V))_{\mathbb{R}} \le \mathbb{V}(p_{U V}, p_U \otimes p_V) \log |\alpha \times \beta| +
\mathrm{negMulLog}(\mathbb{V}(p_{U V}, p_U \otimes p_V)) +
\mathbb{V}(p_{U V}, p_U \otimes p_V)$. -/
theorem toReal_mutualInfoRV_le_of_pmfVariationalDist {Ω : Type*} [MeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (r : PMF Ω) {U : Ω → α} {V : Ω → β} (hU : Measurable U) (hV : Measurable V) :
    (mutualInfoRV U V r.toMeasure).toReal ≤
      pmfVariationalDist (r.map fun ω ↦ (U ω, V ω)) ((r.map U).prod (r.map V)) *
          Real.log (Fintype.card (α × β) : ℝ) +
        Real.negMulLog
          (pmfVariationalDist (r.map fun ω ↦ (U ω, V ω)) ((r.map U).prod (r.map V))) +
        pmfVariationalDist (r.map fun ω ↦ (U ω, V ω)) ((r.map U).prod (r.map V)) := by
  obtain ⟨ω₀, _⟩ := r.support_nonempty
  have _ : Nonempty (α × β) := ⟨(U ω₀, V ω₀)⟩
  have hU_ent : shannonEntropyRVReal U r.toMeasure = pmfShannonEntropyReal (r.map U) := by
    rw [shannonEntropyRVReal_def, PMF.toMeasure_map U r hU, shannonEntropyReal_toMeasure]
  have hV_ent : shannonEntropyRVReal V r.toMeasure = pmfShannonEntropyReal (r.map V) := by
    rw [shannonEntropyRVReal_def, PMF.toMeasure_map V r hV, shannonEntropyReal_toMeasure]
  have hUV_ent : shannonEntropyRVReal (fun ω ↦ (U ω, V ω)) r.toMeasure =
      pmfShannonEntropyReal (r.map fun ω ↦ (U ω, V ω)) := by
    rw [shannonEntropyRVReal_def, PMF.toMeasure_map _ r (hU.prodMk hV),
      shannonEntropyReal_toMeasure]
  rw [toReal_mutualInfoRV_eq_add_sub_joint hU.aemeasurable hV.aemeasurable,
    hU_ent, hV_ent, hUV_ent, ← pmfShannonEntropyReal_prod]
  have hle : pmfShannonEntropyReal ((r.map U).prod (r.map V)) -
      pmfShannonEntropyReal (r.map fun ω ↦ (U ω, V ω)) ≤
      |pmfShannonEntropyReal (r.map fun ω ↦ (U ω, V ω)) -
        pmfShannonEntropyReal ((r.map U).prod (r.map V))| := by
    rw [abs_sub_comm]; exact le_abs_self _
  exact hle.trans (abs_pmfShannonEntropyReal_sub_le
    (r.map fun ω ↦ (U ω, V ω)) ((r.map U).prod (r.map V)))

end VariationalDistance
end Papers.arxiv_2601_09640
end
