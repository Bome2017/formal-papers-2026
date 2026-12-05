module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wangjun Yuan, "Limiting moments of sample
covariance matrices from large fold tensor vectors", arXiv:2610.33687 (v1),
https://arxiv.org/abs/2610.33687. Original paper copyright (c) 2026 Wangjun Yuan, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/
public import PaperLib.Probability.Moments.CarlemanWeakConvergence
public import Papers.arxiv_2610_33687.GraphCombinatorics
public import Papers.arxiv_2610_33687.NormMoments

/-!
# Deterministic Weight Collision Bounds, Main-Term Asymptotics, and PSD Trace Ratios

Deterministic collision and empirical-moment approximation bounds for nonnegative weight sequences,
canonical singleton and identity sequences, positivity and scaling of the asymptotic and normalized
main terms, limiting non-crossing moment Carleman bounds, regime asymptotics ($m_4 = 1$,
$k / n \to 0$, $k / n = O(1)$, and $m_4 > 1$ with $k / n \to \infty$), and Cauchy--Schwarz
monotonicity of consecutive trace ratios for positive semidefinite matrices.

## Main declarations
- `sub_sum_embedding_prod_pow_seqDeg_nonneg`,
  `sub_sum_embedding_prod_pow_seqDeg_le`,
  `exists_abs_sum_embedding_prod_sub_prod_mTau_le`: weight collision bounds and uniform
  weight-coefficient error estimate.
- `constZeroSeq`, `idSeq`,
  `leadingCanonicalSeqFinset_one_eq_singleton`,
  `idSeq_mem_leadingCanonicalSeqFinset`,
  `normalizedMomentMainTerm_eq_inv_pow_mul`,
  `le_asymptoticMomentMainTerm`, `asymptoticMomentMainTerm_pos`,
  `le_normalizedMomentMainTerm`, `normalizedMomentMainTerm_pos`:
  canonical singleton and identity non-crossing sequences and main-term lower bounds and positivity.
- `limitingNoncrossingMoment`,
  `limitingNoncrossingMoment_bounds_of_le_pow`,
  `satisfiesCarlemanSeries_limitingNoncrossingMoment`,
  `normalizedMomentMainTerm_eq_limitingNoncrossingMoment_of_ae_norm_eq_one`,
  `tendsto_normalizedMomentMainTerm_of_tendsto_div_zero`,
  `tendsto_normalizedMomentMainTerm_sub_exp_of_isBigO`,
  `tendsto_normalizedMomentMainTerm_of_tendsto_div`,
  `tendsto_normalizedMomentMainTerm_div_dominant_of_tendsto_atTop`,
  `exists_isBigO_inv_nat_exp_normMomentSum_div_pow`: limiting non-crossing
  moments, Carleman series divergence, and regime limits of `normalizedMomentMainTerm`.
- `div_re_trace_pow_le_div_re_trace_pow`,
  `div_re_trace_normalizedTensorSampleCov_pow_mono`: Cauchy--Schwarz monotonicity
  of consecutive trace ratios for positive semidefinite Hermitian matrices.

## Source correspondence
- `Limiting_moments_20261024_arXiv.tex` (`arXiv:2610.33687v1`):
  - Section 4: `\label{eq-tau-collision-bound}`,
    `\label{eq-tau-coefficient-error}`.
  - Section 6: `\label{cor-normalized-moment-as}`, and Section 6.4 PSD trace-ratio monotonicity.

## Formalization notes
None.
-/

public section

open Asymptotics Filter Finset MeasureTheory ProbabilityTheory Topology
open scoped ComplexOrder

namespace Papers.arxiv_2610_33687

/-! ### Section 4: Weight Collision and Coefficient Error Bounds -/

section WeightCollisionBounds

private lemma full_prod_eq_inv_pow_mul_sum_univ {s p m : ℕ} (τ : ℕ → ℝ) (α : Fin p → Fin s) :
    (∏ a : Fin s, (1 / (m : ℝ)) * ∑ j ∈ Finset.range m, τ j ^ seqDeg a α) =
      (1 / (m : ℝ) ^ s) * ∑ f : Fin s → Fin m, ∏ a : Fin s, τ (f a) ^ seqDeg a α := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_div_pow]
  congr 1
  calc
    (∏ a : Fin s, ∑ j ∈ Finset.range m, τ j ^ seqDeg a α)
      = ∏ a : Fin s, ∑ j : Fin m, τ j ^ seqDeg a α := Finset.prod_congr rfl fun a _ ↦
          (Fin.sum_univ_eq_sum_range (fun j ↦ τ j ^ seqDeg a α) m).symm
    _ = ∑ f : Fin s → Fin m, ∏ a : Fin s, τ (f a) ^ seqDeg a α :=
        Fintype.prod_sum fun (a : Fin s) (j : Fin m) ↦ τ j ^ seqDeg a α

private lemma sum_embedding_eq_sum_filter_injective {s p m : ℕ} (τ : ℕ → ℝ) (α : Fin p → Fin s) :
    (∑ φ : Fin s ↪ Fin m, ∏ a : Fin s, τ (φ a) ^ seqDeg a α) =
      ∑ f ∈ (Finset.univ : Finset (Fin s → Fin m)).filter Function.Injective,
        ∏ a : Fin s, τ (f a) ^ seqDeg a α := by
  let emb : (Fin s ↪ Fin m) ↪ (Fin s → Fin m) := ⟨fun φ ↦ ⇑φ, DFunLike.coe_injective⟩
  have hmap : (Finset.univ : Finset (Fin s ↪ Fin m)).map emb =
      (Finset.univ : Finset (Fin s → Fin m)).filter Function.Injective := by
    ext f; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter, emb]
    exact ⟨fun ⟨φ, hφ⟩ ↦ hφ ▸ φ.injective, fun hf ↦ ⟨⟨f, hf⟩, rfl⟩⟩
  rw [← hmap, Finset.sum_map]; rfl

private lemma sum_univ_sub_sum_filter_injective {s p m : ℕ} (τ : ℕ → ℝ) (α : Fin p → Fin s) :
    (∑ f : Fin s → Fin m, ∏ a : Fin s, τ (f a) ^ seqDeg a α) -
      (∑ f ∈ (Finset.univ : Finset (Fin s → Fin m)).filter Function.Injective,
        ∏ a : Fin s, τ (f a) ^ seqDeg a α) =
      ∑ f ∈ (Finset.univ : Finset (Fin s → Fin m)).filter (fun f ↦ ¬ Function.Injective f),
        ∏ a : Fin s, τ (f a) ^ seqDeg a α :=
  sub_eq_iff_eq_add'.mpr (Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (Fin s → Fin m)) Function.Injective
    (fun f ↦ ∏ a : Fin s, τ (f a) ^ seqDeg a α)).symm

/-- Nonnegativity of the collision difference: for nonnegative
weights $\tau$, $m \ge 1$, and any $\alpha : \mathrm{Fin}\, p \to \mathrm{Fin}\, s$, the full
empirical-moment product dominates the sum restricted to injective embeddings. -/
theorem sub_sum_embedding_prod_pow_seqDeg_nonneg {s p m : ℕ} {τ : ℕ → ℝ}
    (hτ : ∀ j : ℕ, 0 ≤ τ j) (hm : 1 ≤ m) (α : Fin p → Fin s) :
    0 ≤ (∏ a : Fin s, (1 / (m : ℝ)) * ∑ j ∈ Finset.range m, τ j ^ seqDeg a α) -
      (1 / (m : ℝ) ^ s) * ∑ φ : Fin s ↪ Fin m, ∏ a : Fin s, τ (φ a) ^ seqDeg a α := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  rw [full_prod_eq_inv_pow_mul_sum_univ τ α, sum_embedding_eq_sum_filter_injective τ α,
    ← mul_sub, sum_univ_sub_sum_filter_injective]
  exact mul_nonneg (one_div_nonneg.mpr (pow_nonneg hm_pos.le s))
    (Finset.sum_nonneg fun f _ ↦ Finset.prod_nonneg fun a _ ↦ pow_nonneg (hτ _) _)

private lemma sum_filter_pair_eq_prod_mul {s p m : ℕ} (τ : ℕ → ℝ) (α : Fin p → Fin s)
    {a b : Fin s} (hab : a < b) :
    (∑ f ∈ (Finset.univ : Finset (Fin s → Fin m)).filter (fun f ↦ f a = f b),
        ∏ t : Fin s, τ (f t) ^ seqDeg t α) =
      (∑ j ∈ Finset.range m, τ j ^ (seqDeg a α + seqDeg b α)) *
        ∏ t ∈ (Finset.univ.erase a).erase b, ∑ j ∈ Finset.range m, τ j ^ seqDeg t α := by
  let Rest := (Finset.univ.erase a).erase b
  have ha_mem : a ∈ (Finset.univ : Finset (Fin s)).erase b :=
    Finset.mem_erase.mpr ⟨hab.ne, Finset.mem_univ a⟩
  have hRest : Rest = ((Finset.univ : Finset (Fin s)).erase b).erase a := Finset.erase_right_comm
  have ha_not : a ∉ Rest := by simp [Rest]
  have hb_not : b ∉ Rest := by simp [Rest]
  have hprod_split : ∀ f : Fin s → Fin m, f a = f b →
      (∏ t : Fin s, τ (f t) ^ seqDeg t α) =
        τ (f a) ^ (seqDeg a α + seqDeg b α) * ∏ t ∈ Rest, τ (f t) ^ seqDeg t α := fun f hfab ↦ by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b),
      ← Finset.mul_prod_erase _ _ ha_mem, ← hRest, ← hfab, ← mul_assoc, ← pow_add,
      add_comm (seqDeg b α)]
  let e : {f : Fin s → Fin m // f a = f b} ≃ Fin m × (↥Rest → Fin m) :=
    { toFun := fun f ↦ (f.1 a, fun t ↦ f.1 t.1)
      invFun := fun p ↦ ⟨fun t ↦ if ht : t ∈ Rest then p.2 ⟨t, ht⟩ else p.1,
        by simp [ha_not, hb_not]⟩
      left_inv := fun ⟨f, hfab⟩ ↦ Subtype.ext <| funext fun u ↦ by
        by_cases hu : u ∈ Rest
        · simp [hu]
        · have huba : u = b ∨ u = a := by
            simp only [Rest, Finset.mem_erase, Finset.mem_univ, and_true, not_and_or,
              Classical.not_not] at hu
            exact hu
          rcases huba with rfl | rfl
          · simp [hb_not, hfab]
          · simp [ha_not]
      right_inv := fun ⟨j, g⟩ ↦ by
        refine Prod.ext ?_ (funext fun ⟨u, hu⟩ ↦ ?_)
        · dsimp only; rw [dite_eq_right ha_not]
        · dsimp only; rw [dite_eq_left hu] }
  rw [Finset.sum_congr rfl (fun f hf ↦ hprod_split f (Finset.mem_filter.mp hf).2),
    ← Finset.sum_coe_sort ((Finset.univ : Finset (Fin s → Fin m)).filter fun f ↦ f a = f b)
      (fun f ↦ τ (f a) ^ (seqDeg a α + seqDeg b α) * ∏ t ∈ Rest, τ (f t) ^ seqDeg t α),
    Fintype.sum_equiv ((Equiv.subtypeEquivRight fun f ↦ by simp).trans e) _
      (fun p : Fin m × (↥Rest → Fin m) ↦
        τ p.1 ^ (seqDeg a α + seqDeg b α) * ∏ t : ↥Rest, τ (p.2 t) ^ seqDeg t.1 α)
      (fun ⟨f, _⟩ ↦ by
        change τ (f a) ^ (seqDeg a α + seqDeg b α) * ∏ t ∈ Rest, τ (f t) ^ seqDeg t α =
          τ (f a) ^ (seqDeg a α + seqDeg b α) * ∏ t : ↥Rest, τ (f t.1) ^ seqDeg t.1 α
        rw [Finset.prod_coe_sort Rest (fun t ↦ τ (f t) ^ seqDeg t α)]),
    Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]
  congr 1
  · exact Fin.sum_univ_eq_sum_range (fun j ↦ τ j ^ (seqDeg a α + seqDeg b α)) m
  · rw [← Fintype.prod_sum (fun (t : ↥Rest) (j : Fin m) ↦ τ j ^ seqDeg t.1 α),
      ← Finset.prod_coe_sort Rest (fun t ↦ ∑ j ∈ Finset.range m, τ j ^ seqDeg t α)]
    exact Finset.prod_congr rfl fun t _ ↦ Fin.sum_univ_eq_sum_range (fun j ↦ τ j ^ seqDeg t.1 α) m

private lemma sum_biUnion_le_sum_of_nonneg {α β : Type*} [DecidableEq β] (S : Finset α)
    (T : α → Finset β) {g : β → ℝ} (hg : ∀ x, 0 ≤ g x) :
    (∑ x ∈ S.biUnion T, g x) ≤ ∑ i ∈ S, ∑ x ∈ T i, g x := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a U ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : (∑ x ∈ T a ∪ U.biUnion T, g x) ≤
        (∑ x ∈ T a, g x) + ∑ x ∈ U.biUnion T, g x := by
      have h := Finset.sum_union_inter (s₁ := T a) (s₂ := U.biUnion T) (f := g)
      have hinter : 0 ≤ ∑ x ∈ T a ∩ U.biUnion T, g x := Finset.sum_nonneg fun x _ ↦ hg x
      linarith
    linarith

/-- Deterministic collision upper bound: for nonnegative weights
$\tau$, $m \ge 1$, and any $\alpha : \mathrm{Fin}\, p \to \mathrm{Fin}\, s$, the difference between
the full empirical-moment product and the injective-embedding sum is bounded by $1 / m$ times the
sum over pairs $a < b$ of merged empirical moments. -/
theorem sub_sum_embedding_prod_pow_seqDeg_le {s p m : ℕ} {τ : ℕ → ℝ}
    (hτ : ∀ j : ℕ, 0 ≤ τ j) (hm : 1 ≤ m) (α : Fin p → Fin s) :
    (∏ a : Fin s, (1 / (m : ℝ)) * ∑ j ∈ Finset.range m, τ j ^ seqDeg a α) -
        (1 / (m : ℝ) ^ s) * ∑ φ : Fin s ↪ Fin m, ∏ a : Fin s, τ (φ a) ^ seqDeg a α ≤
      (1 / (m : ℝ)) * ∑ ab ∈ (Finset.univ : Finset (Fin s × Fin s)).filter (fun ab ↦ ab.1 < ab.2),
        ((1 / (m : ℝ)) * ∑ j ∈ Finset.range m, τ j ^ (seqDeg ab.1 α + seqDeg ab.2 α)) *
          ∏ t ∈ (Finset.univ.erase ab.1).erase ab.2,
            ((1 / (m : ℝ)) * ∑ j ∈ Finset.range m, τ j ^ seqDeg t α) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  rw [full_prod_eq_inv_pow_mul_sum_univ τ α, sum_embedding_eq_sum_filter_injective τ α,
    ← mul_sub, sum_univ_sub_sum_filter_injective]
  let Pairs := (Finset.univ : Finset (Fin s × Fin s)).filter fun ab ↦ ab.1 < ab.2
  have hcover : (Finset.univ : Finset (Fin s → Fin m)).filter (fun f ↦ ¬ Function.Injective f) ⊆
      Pairs.biUnion fun ab ↦
        (Finset.univ : Finset (Fin s → Fin m)).filter (fun f ↦ f ab.1 = f ab.2) := by
    intro f hf
    have hnot : ¬ Function.Injective f := (Finset.mem_filter.mp hf).2
    rw [Function.Injective] at hnot; push Not at hnot
    obtain ⟨a, b, hfab, hab_ne⟩ := hnot
    rw [Finset.mem_biUnion]
    rcases lt_or_gt_of_ne hab_ne with hlt | hgt
    · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfab⟩⟩
    · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfab.symm⟩⟩
  have hnn : ∀ f : Fin s → Fin m, 0 ≤ ∏ a : Fin s, τ (f a) ^ seqDeg a α :=
    fun f ↦ Finset.prod_nonneg fun a _ ↦ pow_nonneg (hτ _) _
  have hunion_le : (∑ f ∈ (Finset.univ : Finset (Fin s → Fin m)).filter
        (fun f ↦ ¬ Function.Injective f), ∏ a : Fin s, τ (f a) ^ seqDeg a α) ≤
      ∑ ab ∈ Pairs, ∑ f ∈ (Finset.univ : Finset (Fin s → Fin m)).filter
        (fun f ↦ f ab.1 = f ab.2), ∏ a : Fin s, τ (f a) ^ seqDeg a α :=
    (Finset.sum_le_sum_of_subset_of_nonneg hcover fun f _ _ ↦ hnn f).trans
      (sum_biUnion_le_sum_of_nonneg Pairs _ hnn)
  refine (mul_le_mul_of_nonneg_left hunion_le
    (one_div_nonneg.mpr (pow_nonneg hm_pos.le s))).trans_eq ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ab hab ↦ ?_
  have hlt : ab.1 < ab.2 := (Finset.mem_filter.mp hab).2
  rw [sum_filter_pair_eq_prod_mul τ α hlt, Finset.prod_mul_distrib, Finset.prod_const]
  let c := #((Finset.univ.erase ab.1).erase ab.2)
  have hcard : c + 2 = s := by
    have ha_mem : ab.1 ∈ (Finset.univ : Finset (Fin s)).erase ab.2 :=
      Finset.mem_erase.mpr ⟨hlt.ne, Finset.mem_univ ab.1⟩
    dsimp only [c]
    rw [Finset.erase_right_comm, Finset.card_erase_of_mem ha_mem,
      Finset.card_erase_of_mem (Finset.mem_univ ab.2), Finset.card_univ, Fintype.card_fin]
    have h2 : 2 ≤ s := by have := ab.2.isLt; omega
    omega
  have hm_pow : 1 / (m : ℝ) ^ s = (1 / (m : ℝ)) * (1 / (m : ℝ)) * (1 / (m : ℝ)) ^ c := by
    conv_lhs => rw [← hcard]
    rw [one_div_pow, pow_add, pow_two]; ring
  change 1 / (m : ℝ) ^ s * ((∑ j ∈ Finset.range m, τ j ^ (seqDeg ab.1 α + seqDeg ab.2 α)) *
      ∏ t ∈ (Finset.univ.erase ab.1).erase ab.2, ∑ j ∈ Finset.range m, τ j ^ seqDeg t α) =
    1 / (m : ℝ) * ((1 / (m : ℝ) * ∑ j ∈ Finset.range m, τ j ^ (seqDeg ab.1 α + seqDeg ab.2 α)) *
      ((1 / (m : ℝ)) ^ c *
        ∏ t ∈ (Finset.univ.erase ab.1).erase ab.2, ∑ j ∈ Finset.range m, τ j ^ seqDeg t α))
  rw [hm_pow]; ring

private lemma abs_prod_sub_prod_le {ι : Type*} (S : Finset ι) (u v : ι → ℝ) {B : ℝ}
    (hB : 0 ≤ B) (hu : ∀ i ∈ S, |u i| ≤ B) (hv : ∀ i ∈ S, |v i| ≤ B) :
    |∏ i ∈ S, u i - ∏ i ∈ S, v i| ≤ B ^ (#S - 1) * ∑ i ∈ S, |u i - v i| := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a T ha ih =>
    have hcard : #(insert a T) - 1 = #T := by rw [Finset.card_insert_of_notMem ha]; omega
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha, hcard]
    rcases T.eq_empty_or_nonempty with rfl | hT_ne
    · simp
    · have hT_card : 1 ≤ #T := Finset.card_pos.mpr hT_ne
      have hvT : |∏ i ∈ T, v i| ≤ B ^ #T := by
        rw [Finset.abs_prod, ← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
          fun i hi ↦ hv i (Finset.mem_insert_of_mem hi)
      have hu_a : |u a| ≤ B := hu a (Finset.mem_insert_self a T)
      have hih := ih (fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hv i (Finset.mem_insert_of_mem hi))
      have hB_pow : B * B ^ (#T - 1) = B ^ #T := by
        rw [← pow_succ', Nat.sub_add_cancel hT_card]
      calc
        |u a * ∏ i ∈ T, u i - v a * ∏ i ∈ T, v i|
          = |(u a - v a) * (∏ i ∈ T, v i) + u a * (∏ i ∈ T, u i - ∏ i ∈ T, v i)| := by ring_nf
        _ ≤ |(u a - v a) * ∏ i ∈ T, v i| + |u a * (∏ i ∈ T, u i - ∏ i ∈ T, v i)| := abs_add_le _ _
        _ = |u a - v a| * |∏ i ∈ T, v i| + |u a| * |∏ i ∈ T, u i - ∏ i ∈ T, v i| := by
            rw [abs_mul, abs_mul]
        _ ≤ |u a - v a| * B ^ #T + B * (B ^ (#T - 1) * ∑ i ∈ T, |u i - v i|) :=
            add_le_add (mul_le_mul_of_nonneg_left hvT (abs_nonneg _))
              (mul_le_mul hu_a hih (abs_nonneg _) hB)
        _ = B ^ #T * (|u a - v a| + ∑ i ∈ T, |u i - v i|) := by
            rw [← mul_assoc B, hB_pow]; ring

private lemma exists_empirical_moment_le_of_isConvergentWeightSeq {τ mTau : ℕ → ℝ}
    (hτ : IsConvergentWeightSeq τ mTau) (q : ℕ) (hq : 1 ≤ q) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ m : ℕ, 1 ≤ m →
      (1 / (m : ℝ)) * ∑ j ∈ Finset.range m, τ j ^ q ≤ M := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((hτ.tendsto_moment q hq).eventually (gt_mem_nhds (lt_add_one (mTau q))))
  let initMax : ℝ := ∑ m ∈ Finset.range (N + 1),
    (1 / (m : ℝ)) * ∑ j ∈ Finset.range m, τ j ^ q
  refine ⟨max 1 (max (mTau q + 1) initMax), le_max_left _ _, fun m _ ↦ ?_⟩
  rcases le_or_gt N m with hNm | hmN
  · exact (hN m hNm).le.trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (Finset.single_le_sum
      (f := fun r : ℕ ↦ (1 / (r : ℝ)) * ∑ j ∈ Finset.range r, τ j ^ q)
      (fun r _ ↦ mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg r))
        (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (hτ.nonneg _) _))
      (Finset.mem_range.mpr (by omega))).trans ((le_max_right _ _).trans (le_max_right _ _))

private lemma mem_Icc_seqDeg_of_mem_canonicalSeqFinset {s p : ℕ} {α : Fin p → Fin s}
    (hα : α ∈ canonicalSeqFinset s p) (a : Fin s) :
    seqDeg a α ∈ Finset.Icc 1 p := by
  obtain ⟨u, rfl⟩ := (isCanonicalSeq_iff.mp (mem_canonicalSeqFinset.mp hα)).1 a
  have h1 : 1 ≤ seqDeg (α u) α := by
    rw [seqDeg_def]; exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩⟩
  have hp : seqDeg (α u) α ≤ p :=
    (Finset.single_le_sum (f := fun t ↦ seqDeg t α) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ (α u))).trans_eq (sum_seqDeg_eq α)
  exact Finset.mem_Icc.mpr ⟨h1, hp⟩

/-- Uniform weight-coefficient error bound: for a convergent
nonnegative weight sequence $\tau$ and $p \ge 1$, there exists $K \ge 0$ such that for all
$m \ge 1$, $1 \le s \le p$, and $\alpha \in \mathcal{C}_{s,p}$, the normalized injective-embedding
weight sum approximates $\prod_{a=1}^s m_{\deg_a(\alpha)}^{(\tau)}$ within
$K (\max_{1 \le q \le p} |m^{-1} \sum_{j < m} \tau_j^q - m_q^{(\tau)}| + m^{-1})$. -/
theorem exists_abs_sum_embedding_prod_sub_prod_mTau_le {τ mTau : ℕ → ℝ}
    (hτ : IsConvergentWeightSeq τ mTau) {p : ℕ} (hp : 1 ≤ p) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {m : ℕ}, 1 ≤ m → ∀ s ∈ Finset.Icc 1 p, ∀ α ∈ canonicalSeqFinset s p,
      |(1 / (m : ℝ) ^ s) * (∑ φ : Fin s ↪ Fin m, ∏ a : Fin s, τ (φ a) ^ seqDeg a α) -
          ∏ a : Fin s, mTau (seqDeg a α)| ≤
        K * (((Finset.Icc 1 p).sup' ⟨1, Finset.left_mem_Icc.mpr hp⟩ fun q ↦
          |(1 / (m : ℝ)) * (∑ j ∈ Finset.range m, τ j ^ q) - mTau q|) + 1 / (m : ℝ)) := by
  have hall : ∀ q : ℕ, ∃ M : ℝ, 1 ≤ M ∧ (1 ≤ q → ∀ m : ℕ, 1 ≤ m →
      (1 / (m : ℝ)) * ∑ j ∈ Finset.range m, τ j ^ q ≤ M) := fun q ↦ by
    by_cases hq : 1 ≤ q
    · obtain ⟨M, hM1, hM⟩ := exists_empirical_moment_le_of_isConvergentWeightSeq hτ q hq
      exact ⟨M, hM1, fun _ ↦ hM⟩
    · exact ⟨1, le_rfl, fun hq' ↦ absurd hq' hq⟩
  choose Mfun hM1 hM_le using hall
  have hne : (Finset.Icc 1 p).Nonempty := ⟨1, Finset.left_mem_Icc.mpr hp⟩
  let B : ℝ := (Finset.Icc 1 p).sup' hne fun q ↦ max (Mfun q) (mTau q)
  have hB_ge1 : 1 ≤ B := (hM1 1).trans ((le_max_left _ _).trans
    (Finset.le_sup' (fun q ↦ max (Mfun q) (mTau q)) (Finset.left_mem_Icc.mpr hp)))
  have hB_nn : 0 ≤ B := zero_le_one.trans hB_ge1
  let K₁ : ℝ := (p : ℝ) * B ^ (p - 1)
  let K₂ : ℝ := (p : ℝ) ^ 2 * B ^ (p - 1)
  refine ⟨max K₁ K₂, by positivity, fun {m} hm s hs α hα ↦ ?_⟩
  obtain ⟨_, hsp⟩ := Finset.mem_Icc.mp hs
  let emp : ℕ → ℝ := fun q ↦ (1 / (m : ℝ)) * ∑ j ∈ Finset.range m, τ j ^ q
  let supErr : ℝ := (Finset.Icc 1 p).sup' hne fun q ↦ |emp q - mTau q|
  have hemp_nn : ∀ q : ℕ, 0 ≤ emp q := fun q ↦
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (hτ.nonneg _) _)
  have hemp_le_B : ∀ q ∈ Finset.Icc 1 p, emp q ≤ B := fun q hq ↦
    (hM_le q (Finset.mem_Icc.mp hq).1 m hm).trans
      ((le_max_left _ _).trans (Finset.le_sup' (fun r ↦ max (Mfun r) (mTau r)) hq))
  have hmTau_le_B : ∀ q ∈ Finset.Icc 1 p, mTau q ≤ B := fun q hq ↦
    (le_max_right _ _).trans (Finset.le_sup' (fun r ↦ max (Mfun r) (mTau r)) hq)
  let S_inj : ℝ := (1 / (m : ℝ) ^ s) * ∑ φ : Fin s ↪ Fin m, ∏ a : Fin s, τ (φ a) ^ seqDeg a α
  let P_emp : ℝ := ∏ a : Fin s, emp (seqDeg a α)
  let P_lim : ℝ := ∏ a : Fin s, mTau (seqDeg a α)
  have h1 : |S_inj - P_emp| ≤ K₂ * (1 / (m : ℝ)) := by
    rw [abs_sub_comm, abs_of_nonneg (sub_sum_embedding_prod_pow_seqDeg_nonneg hτ.nonneg hm α)]
    let Pairs := (Finset.univ : Finset (Fin s × Fin s)).filter fun ab ↦ ab.1 < ab.2
    have hpair_le : ∀ ab ∈ Pairs, emp (seqDeg ab.1 α + seqDeg ab.2 α) *
        (∏ t ∈ (Finset.univ.erase ab.1).erase ab.2, emp (seqDeg t α)) ≤ B ^ (p - 1) := by
      intro ab hab
      have hlt : ab.1 < ab.2 := (Finset.mem_filter.mp hab).2
      have ha_mem : ab.1 ∈ (Finset.univ : Finset (Fin s)).erase ab.2 :=
        Finset.mem_erase.mpr ⟨hlt.ne, Finset.mem_univ ab.1⟩
      have hsum_le : seqDeg ab.1 α + seqDeg ab.2 α ≤ p := by
        have htot := sum_seqDeg_eq α
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ab.2),
          ← Finset.add_sum_erase _ _ ha_mem] at htot; omega
      have hsum_mem : seqDeg ab.1 α + seqDeg ab.2 α ∈ Finset.Icc 1 p := Finset.mem_Icc.mpr
        ⟨by have := (Finset.mem_Icc.mp (mem_Icc_seqDeg_of_mem_canonicalSeqFinset hα ab.1)).1; omega,
          hsum_le⟩
      have hcard_rest : #((Finset.univ.erase ab.1).erase ab.2) = s - 2 := by
        rw [Finset.erase_right_comm, Finset.card_erase_of_mem ha_mem,
          Finset.card_erase_of_mem (Finset.mem_univ ab.2), Finset.card_univ, Fintype.card_fin]
        omega
      have hprod_rest : (∏ t ∈ (Finset.univ.erase ab.1).erase ab.2, emp (seqDeg t α)) ≤
          B ^ (s - 2) := by
        rw [← hcard_rest, ← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun t _ ↦ hemp_nn _) fun t _ ↦
          hemp_le_B _ (mem_Icc_seqDeg_of_mem_canonicalSeqFinset hα t)
      have hs_ge2 : 2 ≤ s := by have := ab.2.isLt; omega
      have hBs : B * B ^ (s - 2) = B ^ (s - 1) := by
        rw [← pow_succ', show s - 2 + 1 = s - 1 by omega]
      exact (mul_le_mul (hemp_le_B _ hsum_mem) hprod_rest
        (Finset.prod_nonneg fun _ _ ↦ hemp_nn _) hB_nn).trans
        (hBs.le.trans (pow_le_pow_right₀ hB_ge1 (by omega)))
    have hcard_pairs : (#Pairs : ℝ) ≤ (p : ℝ) ^ 2 := by
      have hle : #Pairs ≤ p ^ 2 := (Finset.card_filter_le _ _).trans
        (by rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ← sq]
            exact Nat.pow_le_pow_left hsp 2)
      exact_mod_cast hle
    refine (sub_sum_embedding_prod_pow_seqDeg_le hτ.nonneg hm α).trans ?_
    calc
      (1 / (m : ℝ)) * ∑ ab ∈ Pairs, emp (seqDeg ab.1 α + seqDeg ab.2 α) *
          (∏ t ∈ (Finset.univ.erase ab.1).erase ab.2, emp (seqDeg t α))
        ≤ (1 / (m : ℝ)) * ∑ _ab ∈ Pairs, B ^ (p - 1) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpair_le) (by positivity)
      _ = (1 / (m : ℝ)) * ((#Pairs : ℝ) * B ^ (p - 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (1 / (m : ℝ)) * ((p : ℝ) ^ 2 * B ^ (p - 1)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hcard_pairs (by positivity)) (by positivity)
      _ = K₂ * (1 / (m : ℝ)) := by dsimp only [K₂]; ring
  have hsup_nn : 0 ≤ supErr := (abs_nonneg (emp 1 - mTau 1)).trans
    (Finset.le_sup' (fun q ↦ |emp q - mTau q|) (Finset.left_mem_Icc.mpr hp))
  have h2 : |P_emp - P_lim| ≤ K₁ * supErr := by
    have hprod := abs_prod_sub_prod_le (Finset.univ : Finset (Fin s))
      (fun a ↦ emp (seqDeg a α)) (fun a ↦ mTau (seqDeg a α)) hB_nn
      (fun a _ ↦ by
        rw [abs_of_nonneg (hemp_nn _)]
        exact hemp_le_B _ (mem_Icc_seqDeg_of_mem_canonicalSeqFinset hα a))
      (fun a _ ↦ by
        have hmem := mem_Icc_seqDeg_of_mem_canonicalSeqFinset hα a
        rw [abs_of_pos (hτ.limit_pos _ (Finset.mem_Icc.mp hmem).1)]
        exact hmTau_le_B _ hmem)
    rw [Finset.card_univ, Fintype.card_fin] at hprod
    have hsum_err : (∑ a : Fin s, |emp (seqDeg a α) - mTau (seqDeg a α)|) ≤ (p : ℝ) * supErr := by
      calc
        (∑ a : Fin s, |emp (seqDeg a α) - mTau (seqDeg a α)|)
          ≤ ∑ _a : Fin s, supErr := Finset.sum_le_sum fun a _ ↦
              Finset.le_sup' (fun q ↦ |emp q - mTau q|)
                (mem_Icc_seqDeg_of_mem_canonicalSeqFinset hα a)
        _ = (s : ℝ) * supErr := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ (p : ℝ) * supErr := mul_le_mul_of_nonneg_right (by exact_mod_cast hsp) hsup_nn
    calc
      |P_emp - P_lim| ≤ B ^ (s - 1) * ∑ a : Fin s, |emp (seqDeg a α) - mTau (seqDeg a α)| := hprod
      _ ≤ B ^ (p - 1) * ((p : ℝ) * supErr) :=
          mul_le_mul (pow_le_pow_right₀ hB_ge1 (by omega)) hsum_err
            (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
      _ = K₁ * supErr := by dsimp only [K₁]; ring
  calc
    |S_inj - P_lim| = |(S_inj - P_emp) + (P_emp - P_lim)| := by ring_nf
    _ ≤ |S_inj - P_emp| + |P_emp - P_lim| := abs_add_le _ _
    _ ≤ K₂ * (1 / (m : ℝ)) + K₁ * supErr := add_le_add h1 h2
    _ ≤ max K₁ K₂ * (1 / (m : ℝ)) + max K₁ K₂ * supErr :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_right K₁ K₂) (by positivity))
          (mul_le_mul_of_nonneg_right (le_max_left K₁ K₂) hsup_nn)
    _ = max K₁ K₂ * (supErr + 1 / (m : ℝ)) := by ring

end WeightCollisionBounds

/-! ### Canonical Singleton/Identity Sequences and Main-Term Positivity -/

section CanonicalSequencesAndMainTerm

/-- Constant zero sequence $\alpha = (0, \dots, 0) : \mathrm{Fin}\, p \to \mathrm{Fin}\, 1$,
representing the unique canonical $1$-sequence of length $p \ge 1$. -/
def constZeroSeq (p : ℕ) : Fin p → Fin 1 := fun _ ↦ ⟨0, Nat.zero_lt_one⟩

theorem constZeroSeq_def (p : ℕ) : constZeroSeq p = fun _ ↦ ⟨0, Nat.zero_lt_one⟩ := by rfl

@[simp, grind =]
theorem constZeroSeq_apply (p : ℕ) (u : Fin p) :
    constZeroSeq p u = ⟨0, Nat.zero_lt_one⟩ := by rfl

/-- Identity sequence $\alpha = (0, 1, \dots, p - 1) : \mathrm{Fin}\, p \to \mathrm{Fin}\, p$,
representing the canonical $p$-sequence of length $p$ with all entries distinct. -/
def idSeq (p : ℕ) : Fin p → Fin p := id

theorem idSeq_def (p : ℕ) : idSeq p = id := by rfl

@[simp, grind =]
theorem idSeq_apply (p : ℕ) (u : Fin p) : idSeq p u = u := by rfl

/-- Every letter in $\mathrm{Fin}\, 1$ has frequency $p$ in `constZeroSeq p`. -/
@[simp, grind =]
theorem seqDeg_constZeroSeq (p : ℕ) (a : Fin 1) : seqDeg a (constZeroSeq p) = p := by
  rw [seqDeg_def, Finset.filter_eq_self.mpr fun _ _ ↦ Subsingleton.elim _ _,
    Finset.card_univ, Fintype.card_fin]

/-- Every letter in $\mathrm{Fin}\, p$ has frequency $1$ in `idSeq p`. -/
@[simp, grind =]
theorem seqDeg_idSeq (p : ℕ) (a : Fin p) : seqDeg a (idSeq p) = 1 := by
  rw [seqDeg_def]
  have h : Finset.univ.filter (fun j : Fin p ↦ idSeq p j = a) = {a} := by ext j; simp
  rw [h, Finset.card_singleton]

/-- For $p \ge 1$, the set $\mathcal{C}_{1,p}^{(1)}$ of canonical non-crossing $1$-sequences of
length $p$ equals the singleton `{constZeroSeq p}`. -/
theorem leadingCanonicalSeqFinset_one_eq_singleton {p : ℕ} (hp : 1 ≤ p) :
    leadingCanonicalSeqFinset 1 p = {constZeroSeq p} := by
  ext α
  rw [mem_leadingCanonicalSeqFinset_iff_isNoncrossingSeq le_rfl, Finset.mem_singleton]
  refine ⟨fun _ ↦ funext fun u ↦ Subsingleton.elim (α u) (constZeroSeq p u), ?_⟩
  rintro rfl
  refine ⟨mem_canonicalSeqFinset.mpr (isCanonicalSeq_iff.mpr ⟨fun a ↦ ⟨⟨0, hp⟩,
    Subsingleton.elim _ _⟩, fun _ ↦ Or.inl rfl⟩), ?_⟩
  rw [isNoncrossingSeq_iff, isCrossingSeq_iff]
  rintro ⟨_, _, _, _, _, _, _, _, hne, _⟩
  exact hne (Subsingleton.elim _ _)

/-- For $p \ge 1$, the identity sequence `idSeq p` belongs to $\mathcal{C}_{p,p}^{(1)}$. -/
theorem idSeq_mem_leadingCanonicalSeqFinset {p : ℕ} (hp : 1 ≤ p) :
    idSeq p ∈ leadingCanonicalSeqFinset p p := by
  rw [mem_leadingCanonicalSeqFinset_iff_isNoncrossingSeq hp]
  refine ⟨mem_canonicalSeqFinset.mpr (isCanonicalSeq_iff.mpr ⟨Function.surjective_id, fun u ↦ ?_⟩),
    ?_⟩
  · rcases Nat.eq_zero_or_pos (u : ℕ) with h0 | hpos
    · exact Or.inl h0
    · exact Or.inr ⟨⟨(u : ℕ) - 1, by omega⟩, Fin.lt_def.mpr (by dsimp; omega),
        by simp only [idSeq_apply]; omega⟩
  · rw [isNoncrossingSeq_iff, isCrossingSeq_iff]
    rintro ⟨_, _, _, _, h12, h23, _, he13, _, _⟩
    exact (h12.trans h23).ne he13

/-- Scaling relation `normalizedMomentMainTerm mSeq mTau c n k p = (n ^ (p * k))⁻¹ *
asymptoticMomentMainTerm mSeq mTau c n k p`. -/
theorem normalizedMomentMainTerm_eq_inv_pow_mul (mSeq mTau : ℕ → ℝ) (c : ℝ) (n k p : ℕ) :
    normalizedMomentMainTerm mSeq mTau c n k p =
      (((n : ℝ) ^ (p * k))⁻¹) * asymptoticMomentMainTerm mSeq mTau c n k p := by
  rw [normalizedMomentMainTerm_def, asymptoticMomentMainTerm_def,
    Finset.mul_sum (Finset.Icc 1 p) _ (((n : ℝ) ^ (p * k))⁻¹)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hinner :
      (((n : ℝ) ^ (p * k))⁻¹) *
        (c ^ s * ∑ α ∈ leadingCanonicalSeqFinset s p,
          (∏ a : Fin s, mTau (seqDeg a α)) * (∏ a : Fin s, normMomentSum mSeq n (seqDeg a α)) ^ k) =
      c ^ s * ∑ α ∈ leadingCanonicalSeqFinset s p,
        (((n : ℝ) ^ (p * k))⁻¹) *
          ((∏ a : Fin s, mTau (seqDeg a α)) *
            (∏ a : Fin s, normMomentSum mSeq n (seqDeg a α)) ^ k) := by
    rw [← mul_assoc, mul_comm (((n : ℝ) ^ (p * k))⁻¹) (c ^ s), mul_assoc, Finset.mul_sum]
  rw [hinner]; congr 1
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hprod_div : (∏ a : Fin s, normMomentSum mSeq n (seqDeg a α) / (n : ℝ) ^ seqDeg a α) =
      (∏ a : Fin s, normMomentSum mSeq n (seqDeg a α)) * ((n : ℝ) ^ p)⁻¹ := by
    rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, sum_seqDeg_eq, div_eq_mul_inv]
  rw [hprod_div, mul_pow, inv_pow, ← pow_mul]
  ring

private lemma mTau_prod_pos_of_mem_canonicalSeqFinset {τ mTau : ℕ → ℝ}
    (hτ : IsConvergentWeightSeq τ mTau) {s p : ℕ} {α : Fin p → Fin s}
    (hα : α ∈ canonicalSeqFinset s p) :
    0 < ∏ a : Fin s, mTau (seqDeg a α) :=
  Finset.prod_pos fun a _ ↦
    hτ.limit_pos _ (Finset.mem_Icc.mp (mem_Icc_seqDeg_of_mem_canonicalSeqFinset hα a)).1

/-- Singleton-sequence lower bound $c\, m_p^{(\tau)} H_n(p)^k \le$
`asymptoticMomentMainTerm (absMoment ξ P) mTau c n k p` for $p \ge 1$. -/
theorem le_asymptoticMomentMainTerm {Ω : Type*} [MeasurableSpace Ω] {ξ : Ω → ℂ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hξ : IsAdmissibleBaseEntry ξ P) {c : ℝ} (hc : 0 < c)
    {τ mTau : ℕ → ℝ} (hτ : IsConvergentWeightSeq τ mTau) (n k : ℕ) {p : ℕ} (hp : 1 ≤ p) :
    c * mTau p * (normMomentSum (absMoment ξ P) n p) ^ k ≤
      asymptoticMomentMainTerm (absMoment ξ P) mTau c n k p := by
  rw [asymptoticMomentMainTerm_def]
  have hterm_nn : ∀ s ∈ Finset.Icc 1 p, 0 ≤ c ^ s * ∑ α ∈ leadingCanonicalSeqFinset s p,
      (∏ a : Fin s, mTau (seqDeg a α)) *
        (∏ a : Fin s, normMomentSum (absMoment ξ P) n (seqDeg a α)) ^ k := fun s _ ↦
    mul_nonneg (pow_nonneg hc.le s) (Finset.sum_nonneg fun α hα ↦
      mul_nonneg
        (mTau_prod_pos_of_mem_canonicalSeqFinset hτ
          (leadingCanonicalSeqFinset_subset_canonicalSeqFinset s p hα)).le
        (pow_nonneg (Finset.prod_nonneg fun a _ ↦ normMomentSum_nonneg hξ n _) k))
  refine le_trans ?_ (Finset.single_le_sum hterm_nn (Finset.left_mem_Icc.mpr hp))
  rw [pow_one, leadingCanonicalSeqFinset_one_eq_singleton hp, Finset.sum_singleton]
  simp [seqDeg_constZeroSeq, mul_assoc]

/-- Strict positivity of `asymptoticMomentMainTerm (absMoment ξ P) mTau c n k p` for $n \ge 1$ and
$p \ge 1$. -/
theorem asymptoticMomentMainTerm_pos {Ω : Type*} [MeasurableSpace Ω] {ξ : Ω → ℂ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hξ : IsAdmissibleBaseEntry ξ P) {c : ℝ} (hc : 0 < c)
    {τ mTau : ℕ → ℝ} (hτ : IsConvergentWeightSeq τ mTau) {n : ℕ} (hn : 1 ≤ n) (k : ℕ)
    {p : ℕ} (hp : 1 ≤ p) :
    0 < asymptoticMomentMainTerm (absMoment ξ P) mTau c n k p :=
  (mul_pos (mul_pos hc (hτ.limit_pos p hp))
    (pow_pos (normMomentSum_pos hξ hn p) k)).trans_le
    (le_asymptoticMomentMainTerm hξ hc hτ n k hp)

/-- Identity-sequence lower bound $c^p (m_1^{(\tau)})^p \le$
`normalizedMomentMainTerm (absMoment ξ P) mTau c n k p` for $n \ge 1$ and $p \ge 1$. -/
theorem le_normalizedMomentMainTerm {Ω : Type*} [MeasurableSpace Ω] {ξ : Ω → ℂ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hξ : IsAdmissibleBaseEntry ξ P) {c : ℝ} (hc : 0 < c)
    {τ mTau : ℕ → ℝ} (hτ : IsConvergentWeightSeq τ mTau) {n : ℕ} (hn : 1 ≤ n) (k : ℕ)
    {p : ℕ} (hp : 1 ≤ p) :
    c ^ p * (mTau 1) ^ p ≤ normalizedMomentMainTerm (absMoment ξ P) mTau c n k p := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [normalizedMomentMainTerm_def]
  have hterm_nn : ∀ s ∈ Finset.Icc 1 p, 0 ≤ c ^ s * ∑ α ∈ leadingCanonicalSeqFinset s p,
      (∏ a : Fin s, mTau (seqDeg a α)) *
        (∏ a : Fin s, normMomentSum (absMoment ξ P) n (seqDeg a α) /
          (n : ℝ) ^ seqDeg a α) ^ k := fun s _ ↦
    mul_nonneg (pow_nonneg hc.le s) (Finset.sum_nonneg fun α hα ↦
      mul_nonneg
        (mTau_prod_pos_of_mem_canonicalSeqFinset hτ
          (leadingCanonicalSeqFinset_subset_canonicalSeqFinset s p hα)).le
        (pow_nonneg (Finset.prod_nonneg fun a _ ↦
          div_nonneg (normMomentSum_nonneg hξ n _) (pow_nonneg hn_pos.le _)) k))
  refine le_trans ?_ (Finset.single_le_sum hterm_nn (Finset.right_mem_Icc.mpr hp))
  have hid_le : (∏ a : Fin p, mTau (seqDeg a (idSeq p))) *
      (∏ a : Fin p, normMomentSum (absMoment ξ P) n (seqDeg a (idSeq p)) /
        (n : ℝ) ^ seqDeg a (idSeq p)) ^ k ≤
      ∑ α ∈ leadingCanonicalSeqFinset p p,
        (∏ a : Fin p, mTau (seqDeg a α)) *
          (∏ a : Fin p, normMomentSum (absMoment ξ P) n (seqDeg a α) /
            (n : ℝ) ^ seqDeg a α) ^ k :=
    Finset.single_le_sum
      (f := fun α ↦ (∏ a : Fin p, mTau (seqDeg a α)) *
        (∏ a : Fin p, normMomentSum (absMoment ξ P) n (seqDeg a α) / (n : ℝ) ^ seqDeg a α) ^ k)
      (fun α hα ↦ mul_nonneg
        (mTau_prod_pos_of_mem_canonicalSeqFinset hτ
          (leadingCanonicalSeqFinset_subset_canonicalSeqFinset p p hα)).le
        (pow_nonneg (Finset.prod_nonneg fun a _ ↦
          div_nonneg (normMomentSum_nonneg hξ n _) (pow_nonneg hn_pos.le _)) k))
      (idSeq_mem_leadingCanonicalSeqFinset hp)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hid_le (pow_nonneg hc.le p))
  simp [seqDeg_idSeq, normMomentSum_one hξ.second_moment_eq_one n, hn_pos.ne']

/-- Strict positivity of `normalizedMomentMainTerm (absMoment ξ P) mTau c n k p` for $n \ge 1$ and
$p \ge 1$. -/
theorem normalizedMomentMainTerm_pos {Ω : Type*} [MeasurableSpace Ω] {ξ : Ω → ℂ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hξ : IsAdmissibleBaseEntry ξ P) {c : ℝ} (hc : 0 < c)
    {τ mTau : ℕ → ℝ} (hτ : IsConvergentWeightSeq τ mTau) {n : ℕ} (hn : 1 ≤ n) (k : ℕ)
    {p : ℕ} (hp : 1 ≤ p) :
    0 < normalizedMomentMainTerm (absMoment ξ P) mTau c n k p :=
  (mul_pos (pow_pos hc p) (pow_pos (hτ.limit_pos 1 le_rfl) p)).trans_le
    (le_normalizedMomentMainTerm hξ hc hτ hn k hp)

end CanonicalSequencesAndMainTerm

/-! ### Section 6: Limiting Non-Crossing Moments, Carleman Growth, and Regime Limits -/

section LimitingMomentsAndRegimes

/-- Limiting non-crossing spectral moment sequence
$m_p = \sum_{s=1}^p c^s \sum_{\alpha \in \mathcal{C}_{s,p}^{(1)}}
\prod_{a=1}^s m_{\deg_a(\alpha)}^{(\tau)}$ for $p \ge 1$, normalized by $m_0 = 1$. -/
noncomputable def limitingNoncrossingMoment (mTau : ℕ → ℝ) (c : ℝ) (p : ℕ) : ℝ :=
  if p = 0 then 1
  else ∑ s ∈ Finset.Icc 1 p, c ^ s * ∑ α ∈ leadingCanonicalSeqFinset s p,
    ∏ a : Fin s, mTau (seqDeg a α)

theorem limitingNoncrossingMoment_def (mTau : ℕ → ℝ) (c : ℝ) (p : ℕ) :
    limitingNoncrossingMoment mTau c p =
      if p = 0 then 1
      else ∑ s ∈ Finset.Icc 1 p, c ^ s * ∑ α ∈ leadingCanonicalSeqFinset s p,
        ∏ a : Fin s, mTau (seqDeg a α) := by rfl

@[simp, grind =]
theorem limitingNoncrossingMoment_zero (mTau : ℕ → ℝ) (c : ℝ) :
    limitingNoncrossingMoment mTau c 0 = 1 := by simp [limitingNoncrossingMoment]

/-- Explicit sum formula for `limitingNoncrossingMoment` when $p \ge 1$. -/
theorem limitingNoncrossingMoment_of_one_le (mTau : ℕ → ℝ) (c : ℝ) {p : ℕ} (hp : 1 ≤ p) :
    limitingNoncrossingMoment mTau c p =
      ∑ s ∈ Finset.Icc 1 p, c ^ s * ∑ α ∈ leadingCanonicalSeqFinset s p,
        ∏ a : Fin s, mTau (seqDeg a α) := by
  rw [limitingNoncrossingMoment_def, ite_eq_right (by omega : p ≠ 0)]

/-- Growth bound $0 \le m_p \le (4 A \max(1, c))^p p^p$ for `limitingNoncrossingMoment` under
$0 \le m_q^{(\tau)} \le A^q q^q$. -/
theorem limitingNoncrossingMoment_bounds_of_le_pow {mTau : ℕ → ℝ} {c A : ℝ}
    (hc : 0 ≤ c) (hA : 0 < A)
    (hmTau : ∀ q : ℕ, 1 ≤ q → 0 ≤ mTau q ∧ mTau q ≤ A ^ q * (q : ℝ) ^ q)
    {p : ℕ} (hp : 1 ≤ p) :
    0 ≤ limitingNoncrossingMoment mTau c p ∧
      limitingNoncrossingMoment mTau c p ≤ (4 * A * max 1 c) ^ p * (p : ℝ) ^ p := by
  rw [limitingNoncrossingMoment_of_one_le mTau c hp]
  have hnn : 0 ≤ ∑ s ∈ Finset.Icc 1 p, c ^ s * ∑ α ∈ leadingCanonicalSeqFinset s p,
      ∏ a : Fin s, mTau (seqDeg a α) :=
    Finset.sum_nonneg fun s _ ↦ mul_nonneg (pow_nonneg hc s)
      (Finset.sum_nonneg fun α hα ↦ Finset.prod_nonneg fun a _ ↦
        (hmTau _ (Finset.mem_Icc.mp (mem_Icc_seqDeg_of_mem_canonicalSeqFinset
          (leadingCanonicalSeqFinset_subset_canonicalSeqFinset s p hα) a)).1).1)
  refine ⟨hnn, ?_⟩
  have hterm_le : ∀ s ∈ Finset.Icc 1 p, ∀ α ∈ leadingCanonicalSeqFinset s p,
      (∏ a : Fin s, mTau (seqDeg a α)) ≤ A ^ p * (p : ℝ) ^ p := fun s _ α hα ↦ by
    have hcan := leadingCanonicalSeqFinset_subset_canonicalSeqFinset s p hα
    calc
      (∏ a : Fin s, mTau (seqDeg a α))
        ≤ ∏ a : Fin s, (A ^ seqDeg a α * (seqDeg a α : ℝ) ^ seqDeg a α) :=
          Finset.prod_le_prod₀
            (fun a _ ↦ (hmTau _ (Finset.mem_Icc.mp
              (mem_Icc_seqDeg_of_mem_canonicalSeqFinset hcan a)).1).1)
            (fun a _ ↦ (hmTau _ (Finset.mem_Icc.mp
              (mem_Icc_seqDeg_of_mem_canonicalSeqFinset hcan a)).1).2)
      _ ≤ ∏ a : Fin s, (A ^ seqDeg a α * (p : ℝ) ^ seqDeg a α) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun a _ ↦
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (Nat.cast_nonneg _)
                (by exact_mod_cast (Finset.mem_Icc.mp
                  (mem_Icc_seqDeg_of_mem_canonicalSeqFinset hcan a)).2) _)
              (pow_nonneg hA.le _)
      _ = A ^ p * (p : ℝ) ^ p := by
          rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
            sum_seqDeg_eq]
  have hmax_ge1 : 1 ≤ max 1 c := le_max_left 1 c
  have hcs_le : ∀ s ∈ Finset.Icc 1 p, c ^ s ≤ (max 1 c) ^ p := fun s hs ↦
    (pow_le_pow_left₀ hc (le_max_right 1 c) s).trans
      (pow_le_pow_right₀ hmax_ge1 (Finset.mem_Icc.mp hs).2)
  have hcat : (∑ s ∈ Finset.Icc 1 p, (#(leadingCanonicalSeqFinset s p) : ℝ)) ≤ (4 : ℝ) ^ p := by
    exact_mod_cast sum_card_leadingCanonicalSeqFinset_le_four_pow p
  calc
    (∑ s ∈ Finset.Icc 1 p, c ^ s * ∑ α ∈ leadingCanonicalSeqFinset s p,
        ∏ a : Fin s, mTau (seqDeg a α))
      ≤ ∑ s ∈ Finset.Icc 1 p, (max 1 c) ^ p *
          ∑ _α ∈ leadingCanonicalSeqFinset s p, (A ^ p * (p : ℝ) ^ p) :=
        Finset.sum_le_sum fun s hs ↦ mul_le_mul (hcs_le s hs)
          (Finset.sum_le_sum (hterm_le s hs))
          (Finset.sum_nonneg fun α hα ↦ Finset.prod_nonneg fun a _ ↦
            (hmTau _ (Finset.mem_Icc.mp (mem_Icc_seqDeg_of_mem_canonicalSeqFinset
              (leadingCanonicalSeqFinset_subset_canonicalSeqFinset s p hα) a)).1).1)
          (pow_nonneg (zero_le_one.trans hmax_ge1) p)
    _ = ((∑ s ∈ Finset.Icc 1 p, (#(leadingCanonicalSeqFinset s p) : ℝ)) *
          (max 1 c) ^ p) * (A ^ p * (p : ℝ) ^ p) := by
        simp_rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ← Finset.sum_mul, ← Finset.mul_sum]
        ring
    _ ≤ ((4 : ℝ) ^ p * (max 1 c) ^ p) * (A ^ p * (p : ℝ) ^ p) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcat (pow_nonneg (zero_le_one.trans hmax_ge1) p))
          (by positivity)
    _ = (4 * A * max 1 c) ^ p * (p : ℝ) ^ p := by rw [mul_pow, mul_pow]; ring

/-- Carleman's series condition holds for `r ↦ √(limitingNoncrossingMoment mTau c (2 * r))`
whenever $0 \le c$ and $0 \le m_q^{(\tau)} \le A^q q^q$ for some $A > 0$. -/
theorem satisfiesCarlemanSeries_limitingNoncrossingMoment {mTau : ℕ → ℝ} {c A : ℝ}
    (hc : 0 ≤ c) (hA : 0 < A)
    (hmTau : ∀ q : ℕ, 1 ≤ q → 0 ≤ mTau q ∧ mTau q ≤ A ^ q * (q : ℝ) ^ q) :
    SatisfiesCarlemanSeries (fun r : ℕ ↦ Real.sqrt (limitingNoncrossingMoment mTau c (2 * r))) := by
  have hmax : 0 < 4 * A * max 1 c :=
    mul_pos (by positivity) (zero_lt_one.trans_le (le_max_left 1 c))
  refine satisfiesCarlemanSeries_of_le_two_mul_pow (A := 4 * A * max 1 c) hmax fun r hr ↦ ?_
  obtain ⟨h1, h2⟩ := limitingNoncrossingMoment_bounds_of_le_pow hc hA hmTau (p := 2 * r) (by omega)
  exact ⟨h1, h2.trans_eq (by rw [Nat.cast_mul, Nat.cast_ofNat, ← mul_pow])⟩

/-- In the unit-modulus case $\|\xi\| = 1$ almost surely, `normalizedMomentMainTerm` equals
`limitingNoncrossingMoment` identically for all $n \ge 1$, $k \in \mathbb{N}$, and $p \ge 1$. -/
theorem normalizedMomentMainTerm_eq_limitingNoncrossingMoment_of_ae_norm_eq_one
    {Ω : Type*} [MeasurableSpace Ω] {ξ : Ω → ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hae : ∀ᵐ ω ∂P, ‖ξ ω‖ = 1) (mTau : ℕ → ℝ) (c : ℝ) {n : ℕ} (hn : 1 ≤ n) (k : ℕ)
    {p : ℕ} (hp : 1 ≤ p) :
    normalizedMomentMainTerm (absMoment ξ P) mTau c n k p =
      limitingNoncrossingMoment mTau c p := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [normalizedMomentMainTerm_def, limitingNoncrossingMoment_of_one_le mTau c hp]
  refine Finset.sum_congr rfl fun s _ ↦ congrArg (c ^ s * ·) (Finset.sum_congr rfl fun α _ ↦ ?_)
  have h1 : (∏ a : Fin s, normMomentSum (absMoment ξ P) n (seqDeg a α) /
      (n : ℝ) ^ seqDeg a α) = 1 :=
    Finset.prod_eq_one fun a _ ↦ by
      rw [normMomentSum_eq_pow_of_ae_norm_eq_one hae, div_self (pow_ne_zero _ hn0)]
  rw [h1, one_pow, mul_one]

private lemma normMoment_prod_pow_eq_exp {Ω : Type*} [MeasurableSpace Ω] {ξ : Ω → ℂ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hξ : IsAdmissibleBaseEntry ξ P) {n : ℕ}
    (hn : 1 ≤ n) (k : ℕ) {s p : ℕ} (α : Fin p → Fin s) :
    (∏ a : Fin s, normMomentSum (absMoment ξ P) n (seqDeg a α) / (n : ℝ) ^ seqDeg a α) ^ k =
      Real.exp ((k : ℝ) * ∑ a : Fin s,
        Real.log (normMomentSum (absMoment ξ P) n (seqDeg a α) / (n : ℝ) ^ seqDeg a α)) := by
  have hpos : ∀ a : Fin s,
      0 < normMomentSum (absMoment ξ P) n (seqDeg a α) / (n : ℝ) ^ seqDeg a α := fun a ↦
    zero_lt_one.trans_le (one_le_normMomentSum_div_pow hξ hn (seqDeg a α))
  rw [← Real.exp_log (Finset.prod_pos fun a _ ↦ hpos a), ← Real.exp_nat_mul,
    Real.log_prod fun a _ ↦ (hpos a).ne']

private lemma exists_abs_sum_log_normMomentSum_sub_le {Ω : Type*} [MeasurableSpace Ω]
    {ξ : Ω → ℂ} {P : Measure Ω} [IsProbabilityMeasure P] (hξ : IsAdmissibleBaseEntry ξ P)
    {p : ℕ} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ}, 1 ≤ n → ∀ s ∈ Finset.Icc 1 p, ∀ α ∈ canonicalSeqFinset s p,
      |(∑ a : Fin s, Real.log (normMomentSum (absMoment ξ P) n (seqDeg a α) /
            (n : ℝ) ^ seqDeg a α)) -
        ((absMoment ξ P 4 - 1) / (n : ℝ)) * ∑ a : Fin s, ((seqDeg a α).choose 2 : ℝ)| ≤
        C / (n : ℝ) ^ 2 := by
  have hall : ∀ d : ℕ, ∃ C_d : ℝ, 0 ≤ C_d ∧ (1 ≤ d → ∀ n : ℕ, 1 ≤ n →
      |Real.log (normMomentSum (absMoment ξ P) n d / (n : ℝ) ^ d) -
        (d.choose 2 : ℝ) * (absMoment ξ P 4 - 1) / (n : ℝ)| ≤ C_d / (n : ℝ) ^ 2) := fun d ↦ by
    by_cases hd : 1 ≤ d
    · obtain ⟨C_d, hC0, hC⟩ := exists_abs_log_normMomentSum_div_pow_sub_le hξ hd
      exact ⟨C_d, hC0, fun _ ↦ hC⟩
    · exact ⟨0, le_rfl, fun hd' ↦ absurd hd' hd⟩
  choose Cfun hC0 hC_le using hall
  have hne : (Finset.Icc 1 p).Nonempty := ⟨1, Finset.left_mem_Icc.mpr hp⟩
  let Cmax : ℝ := (Finset.Icc 1 p).sup' hne Cfun
  have hCmax_nn : 0 ≤ Cmax := (hC0 1).trans (Finset.le_sup' Cfun (Finset.left_mem_Icc.mpr hp))
  refine ⟨(p : ℝ) * Cmax, by positivity, fun {n} hn s hs α hα ↦ ?_⟩
  have hsp : s ≤ p := (Finset.mem_Icc.mp hs).2
  have hrw : ((absMoment ξ P 4 - 1) / (n : ℝ)) * (∑ a : Fin s, ((seqDeg a α).choose 2 : ℝ)) =
      ∑ a : Fin s, ((seqDeg a α).choose 2 : ℝ) * (absMoment ξ P 4 - 1) / (n : ℝ) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrw, ← Finset.sum_sub_distrib]
  calc
    |∑ a : Fin s, (Real.log (normMomentSum (absMoment ξ P) n (seqDeg a α) / (n : ℝ) ^ seqDeg a α) -
        ((seqDeg a α).choose 2 : ℝ) * (absMoment ξ P 4 - 1) / (n : ℝ))|
      ≤ ∑ a : Fin s, |Real.log (normMomentSum (absMoment ξ P) n (seqDeg a α) /
          (n : ℝ) ^ seqDeg a α) - ((seqDeg a α).choose 2 : ℝ) * (absMoment ξ P 4 - 1) / (n : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : Fin s, Cmax / (n : ℝ) ^ 2 := Finset.sum_le_sum fun a _ ↦ by
        have hmem := mem_Icc_seqDeg_of_mem_canonicalSeqFinset hα a
        exact (hC_le _ (Finset.mem_Icc.mp hmem).1 n hn).trans
          (div_le_div_of_nonneg_right (Finset.le_sup' Cfun hmem) (sq_nonneg (n : ℝ)))
    _ = (s : ℝ) * (Cmax / (n : ℝ) ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ (p : ℝ) * (Cmax / (n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hsp) (by positivity)
    _ = ((p : ℝ) * Cmax) / (n : ℝ) ^ 2 := (mul_div_assoc _ _ _).symm

/-- Small-$k$ regime limit: when $k(n) / n \to 0$,
`normalizedMomentMainTerm` converges to `limitingNoncrossingMoment mTau c p` for every $p \ge 1$. -/
theorem tendsto_normalizedMomentMainTerm_of_tendsto_div_zero {Ω : Type*} [MeasurableSpace Ω]
    {ξ : Ω → ℂ} {P : Measure Ω} [IsProbabilityMeasure P] (hξ : IsAdmissibleBaseEntry ξ P)
    (mTau : ℕ → ℝ) (c : ℝ) {k : ℕ+ → ℕ} {p : ℕ} (hp : 1 ≤ p)
    (hk : Filter.Tendsto (fun n : ℕ+ ↦ (k n : ℝ) / (n : ℕ)) Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun n : ℕ+ ↦ normalizedMomentMainTerm (absMoment ξ P) mTau c (n : ℕ) (k n) p)
      Filter.atTop (nhds (limitingNoncrossingMoment mTau c p)) := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_sum_log_normMomentSum_sub_le hξ hp
  rw [limitingNoncrossingMoment_of_one_le mTau c hp]
  have hcongr : (fun n : ℕ+ ↦ normalizedMomentMainTerm (absMoment ξ P) mTau c (n : ℕ) (k n) p) =
      fun n : ℕ+ ↦ ∑ s ∈ Finset.Icc 1 p, c ^ s * ∑ α ∈ leadingCanonicalSeqFinset s p,
        (∏ a : Fin s, mTau (seqDeg a α)) *
          Real.exp ((k n : ℝ) * ∑ a : Fin s,
            Real.log (normMomentSum (absMoment ξ P) (n : ℕ) (seqDeg a α) /
              ((n : ℕ) : ℝ) ^ seqDeg a α)) := by
    ext n; rw [normalizedMomentMainTerm_def]
    refine Finset.sum_congr rfl fun s _ ↦ congrArg (c ^ s * ·) (Finset.sum_congr rfl fun α _ ↦ ?_)
    rw [normMoment_prod_pow_eq_exp hξ n.pos (k n) α]
  rw [hcongr]
  refine tendsto_finsetSum (Finset.Icc 1 p) fun s hs ↦ Tendsto.const_mul (c ^ s) <|
    tendsto_finsetSum (leadingCanonicalSeqFinset s p) fun α hα ↦ ?_
  have hcan := leadingCanonicalSeqFinset_subset_canonicalSeqFinset s p hα
  suffices hexp : Filter.Tendsto (fun n : ℕ+ ↦ Real.exp ((k n : ℝ) * ∑ a : Fin s,
      Real.log (normMomentSum (absMoment ξ P) (n : ℕ) (seqDeg a α) /
        ((n : ℕ) : ℝ) ^ seqDeg a α))) Filter.atTop (nhds 1) by
    simpa only [mul_one] using hexp.const_mul (∏ a : Fin s, mTau (seqDeg a α))
  rw [← Real.exp_zero]
  refine Filter.Tendsto.rexp ?_
  let Kα : ℝ := |absMoment ξ P 4 - 1| * (∑ a : Fin s, ((seqDeg a α).choose 2 : ℝ)) + C
  have hmaj : Filter.Tendsto (fun n : ℕ+ ↦ Kα * ((k n : ℝ) / (n : ℕ))) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using hk.const_mul Kα
  refine squeeze_zero_norm (fun n ↦ ?_) hmaj
  rw [Real.norm_eq_abs]
  have hn_pos : (0 : ℝ) < ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
  have hn_ge1 : (1 : ℝ) ≤ ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
  have hbound := hC n.pos s hs α hcan
  let S_log := ∑ a : Fin s,
    Real.log (normMomentSum (absMoment ξ P) (n : ℕ) (seqDeg a α) / ((n : ℕ) : ℝ) ^ seqDeg a α)
  let S_ch := ((absMoment ξ P 4 - 1) / ((n : ℕ) : ℝ)) * ∑ a : Fin s, ((seqDeg a α).choose 2 : ℝ)
  have hS_le : |S_log| ≤ Kα / ((n : ℕ) : ℝ) := by
    have h1 : |S_log| ≤ |S_ch| + C / ((n : ℕ) : ℝ) ^ 2 :=
      (by ring_nf : |S_log| = |(S_log - S_ch) + S_ch|).le.trans
        ((abs_add_le _ _).trans ((add_le_add_left hbound _).trans_eq (add_comm _ _)))
    have hsum_nn : 0 ≤ ∑ a : Fin s, ((seqDeg a α).choose 2 : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have h2 : |S_ch| =
        (|absMoment ξ P 4 - 1| * ∑ a : Fin s, ((seqDeg a α).choose 2 : ℝ)) / ((n : ℕ) : ℝ) := by
      dsimp only [S_ch]
      rw [abs_mul, abs_div, abs_of_pos hn_pos, abs_of_nonneg hsum_nn, div_mul_eq_mul_div]
    have h3 : C / ((n : ℕ) : ℝ) ^ 2 ≤ C / ((n : ℕ) : ℝ) :=
      div_le_div_of_nonneg_left hC0 hn_pos (by nlinarith)
    dsimp only [Kα]; rw [add_div]; linarith
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (k n))]
  exact (mul_le_mul_of_nonneg_left hS_le (Nat.cast_nonneg _)).trans_eq (by ring)

/-- Linear-$k$ asymptotic approximation: when
$k(n) / n = O(1)$, `normalizedMomentMainTerm` is approximated within $o(1)$ by the exponential
fourth-moment sum over $\mathcal{C}_{s,p}^{(1)}$. -/
theorem tendsto_normalizedMomentMainTerm_sub_exp_of_isBigO {Ω : Type*} [MeasurableSpace Ω]
    {ξ : Ω → ℂ} {P : Measure Ω} [IsProbabilityMeasure P] (hξ : IsAdmissibleBaseEntry ξ P)
    (mTau : ℕ → ℝ) (c : ℝ) {k : ℕ+ → ℕ} {p : ℕ} (hp : 1 ≤ p)
    (hk : (fun n : ℕ+ ↦ (k n : ℝ) / (n : ℕ)) =O[Filter.atTop] (fun _ : ℕ+ ↦ (1 : ℝ))) :
    Filter.Tendsto (fun n : ℕ+ ↦
      normalizedMomentMainTerm (absMoment ξ P) mTau c (n : ℕ) (k n) p -
        ∑ s ∈ Finset.Icc 1 p, c ^ s * ∑ α ∈ leadingCanonicalSeqFinset s p,
          (∏ a : Fin s, mTau (seqDeg a α)) *
            Real.exp (((k n : ℝ) / (n : ℕ)) * (absMoment ξ P 4 - 1) *
              ∑ a : Fin s, ((seqDeg a α).choose 2 : ℝ)))
      Filter.atTop (nhds 0) := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_sum_log_normMomentSum_sub_le hξ hp
  obtain ⟨M₀, hM₀⟩ := hk.bound
  let M : ℝ := max M₀ 0
  have hev_k : ∀ᶠ n : ℕ+ in Filter.atTop, (k n : ℝ) / ((n : ℕ) : ℝ) ≤ M :=
    hM₀.mono fun n hn ↦ by
      rw [Real.norm_of_nonneg (by positivity), norm_one, mul_one] at hn
      exact hn.trans (le_max_left _ _)
  have hrw : (fun n : ℕ+ ↦
      normalizedMomentMainTerm (absMoment ξ P) mTau c (n : ℕ) (k n) p -
        ∑ s ∈ Finset.Icc 1 p, c ^ s * ∑ α ∈ leadingCanonicalSeqFinset s p,
          (∏ a : Fin s, mTau (seqDeg a α)) *
            Real.exp (((k n : ℝ) / (n : ℕ)) * (absMoment ξ P 4 - 1) *
              ∑ a : Fin s, ((seqDeg a α).choose 2 : ℝ))) =
      fun n : ℕ+ ↦ ∑ s ∈ Finset.Icc 1 p, c ^ s * ∑ α ∈ leadingCanonicalSeqFinset s p,
        (∏ a : Fin s, mTau (seqDeg a α)) *
          (Real.exp ((k n : ℝ) * ∑ a : Fin s,
              Real.log (normMomentSum (absMoment ξ P) (n : ℕ) (seqDeg a α) /
                ((n : ℕ) : ℝ) ^ seqDeg a α)) -
            Real.exp (((k n : ℝ) / (n : ℕ)) * (absMoment ξ P 4 - 1) *
              ∑ a : Fin s, ((seqDeg a α).choose 2 : ℝ))) := by
    ext n; rw [normalizedMomentMainTerm_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    exact congrArg (c ^ s * ·) (Finset.sum_congr rfl fun α _ ↦ by
      rw [normMoment_prod_pow_eq_exp hξ n.pos (k n) α, ← mul_sub])
  rw [hrw, show (0 : ℝ) = ∑ s ∈ Finset.Icc 1 p, c ^ s *
      ∑ _α ∈ leadingCanonicalSeqFinset s p, (0 : ℝ) by simp]
  refine tendsto_finsetSum (Finset.Icc 1 p) fun s hs ↦ Tendsto.const_mul (c ^ s) <|
    tendsto_finsetSum (leadingCanonicalSeqFinset s p) fun α hα ↦ ?_
  have hcan := leadingCanonicalSeqFinset_subset_canonicalSeqFinset s p hα
  let X : ℕ+ → ℝ := fun n ↦ (k n : ℝ) * ∑ a : Fin s,
    Real.log (normMomentSum (absMoment ξ P) (n : ℕ) (seqDeg a α) / ((n : ℕ) : ℝ) ^ seqDeg a α)
  let Y : ℕ+ → ℝ := fun n ↦ ((k n : ℝ) / (n : ℕ)) * (absMoment ξ P 4 - 1) *
    ∑ a : Fin s, ((seqDeg a α).choose 2 : ℝ)
  have hdiff_zero : Filter.Tendsto (fun n : ℕ+ ↦ X n - Y n) Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun n : ℕ+ ↦ M * C / ((n : ℕ) : ℝ)) Filter.atTop (nhds 0) :=
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).comp
        (Filter.tendsto_atTop.mpr fun b ↦ Filter.eventually_atTop.mpr ⟨⟨max b 1, by positivity⟩,
          fun n hn ↦ (le_max_left b 1).trans (Subtype.coe_le_coe.mpr hn)⟩)
    refine squeeze_zero_norm' (hev_k.mono fun n hkn ↦ ?_) hinv
    rw [Real.norm_eq_abs]
    have hn_pos : (0 : ℝ) < ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
    have halg : X n - Y n = (k n : ℝ) *
        ((∑ a : Fin s, Real.log (normMomentSum (absMoment ξ P) (n : ℕ) (seqDeg a α) /
            ((n : ℕ) : ℝ) ^ seqDeg a α)) -
          ((absMoment ξ P 4 - 1) / ((n : ℕ) : ℝ)) *
            ∑ a : Fin s, ((seqDeg a α).choose 2 : ℝ)) := by dsimp only [X, Y]; ring
    rw [halg, abs_mul, abs_of_nonneg (Nat.cast_nonneg (k n))]
    calc
      (k n : ℝ) * |_ - _| ≤ (k n : ℝ) * (C / ((n : ℕ) : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (hC n.pos s hs α hcan) (Nat.cast_nonneg _)
      _ = ((k n : ℝ) / ((n : ℕ) : ℝ)) * (C / ((n : ℕ) : ℝ)) := by rw [sq]; field_simp [hn_pos.ne']
      _ ≤ M * (C / ((n : ℕ) : ℝ)) := mul_le_mul_of_nonneg_right hkn (div_nonneg hC0 hn_pos.le)
      _ = M * C / ((n : ℕ) : ℝ) := (mul_div_assoc M C _).symm
  have hexp_diff : Filter.Tendsto (fun n : ℕ+ ↦ Real.exp (X n) - Real.exp (Y n))
      Filter.atTop (nhds 0) := by
    let B_Y : ℝ := M * |absMoment ξ P 4 - 1| * ∑ a : Fin s, ((seqDeg a α).choose 2 : ℝ)
    have hmaj : Filter.Tendsto
        (fun n : ℕ+ ↦ Real.exp B_Y * |Real.exp (X n - Y n) - 1|) Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto (fun n : ℕ+ ↦ Real.exp (X n - Y n) - 1)
          Filter.atTop (nhds (Real.exp 0 - 1)) := hdiff_zero.rexp.sub_const 1
      rw [Real.exp_zero, sub_self] at h0
      simpa only [abs_zero, mul_zero] using h0.abs.const_mul (Real.exp B_Y)
    refine squeeze_zero_norm' (hev_k.mono fun n hkn ↦ ?_) hmaj
    rw [Real.norm_eq_abs]
    have hY_le : Y n ≤ B_Y := by
      dsimp only [Y, B_Y]
      have hm4_nn : 0 ≤ absMoment ξ P 4 - 1 := sub_nonneg.mpr (one_le_absMoment_four hξ)
      have hsum_nn : 0 ≤ ∑ a : Fin s, ((seqDeg a α).choose 2 : ℝ) :=
        Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
      rw [abs_of_nonneg hm4_nn]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hkn hm4_nn) hsum_nn
    have hfac : Real.exp (X n) - Real.exp (Y n) = Real.exp (Y n) * (Real.exp (X n - Y n) - 1) := by
      rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
    rw [hfac, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hY_le) (abs_nonneg _)
  simpa only [mul_zero] using hexp_diff.const_mul (∏ a : Fin s, mTau (seqDeg a α))

/-- Linear-$k$ regime limit: when $k(n) / n \to d$,
`normalizedMomentMainTerm` converges to the deformed non-crossing moment sum weighted by
$\exp(d (m_4 - 1) \sum_a \binom{\deg_a(\alpha)}{2})$. -/
theorem tendsto_normalizedMomentMainTerm_of_tendsto_div {Ω : Type*} [MeasurableSpace Ω]
    {ξ : Ω → ℂ} {P : Measure Ω} [IsProbabilityMeasure P] (hξ : IsAdmissibleBaseEntry ξ P)
    (mTau : ℕ → ℝ) (c d : ℝ) {k : ℕ+ → ℕ} {p : ℕ} (hp : 1 ≤ p)
    (hk : Filter.Tendsto (fun n : ℕ+ ↦ (k n : ℝ) / (n : ℕ)) Filter.atTop (nhds d)) :
    Filter.Tendsto
      (fun n : ℕ+ ↦ normalizedMomentMainTerm (absMoment ξ P) mTau c (n : ℕ) (k n) p)
      Filter.atTop
      (nhds (∑ s ∈ Finset.Icc 1 p, c ^ s * ∑ α ∈ leadingCanonicalSeqFinset s p,
        (∏ a : Fin s, mTau (seqDeg a α)) *
          Real.exp (d * (absMoment ξ P 4 - 1) *
            ∑ a : Fin s, ((seqDeg a α).choose 2 : ℝ)))) := by
  have hk_bigO : (fun n : ℕ+ ↦ (k n : ℝ) / (n : ℕ)) =O[Filter.atTop] (fun _ : ℕ+ ↦ (1 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound (|d| + 1) ?_
    filter_upwards [hk.eventually (Metric.ball_mem_nhds d zero_lt_one)] with n hn
    rw [Real.dist_eq] at hn
    rw [Real.norm_eq_abs, norm_one, mul_one]
    linarith [abs_sub_abs_le_abs_sub ((k n : ℝ) / (n : ℕ)) d]
  have hsub := tendsto_normalizedMomentMainTerm_sub_exp_of_isBigO hξ mTau c hp hk_bigO
  have hexp_lim : Filter.Tendsto (fun n : ℕ+ ↦
      ∑ s ∈ Finset.Icc 1 p, c ^ s * ∑ α ∈ leadingCanonicalSeqFinset s p,
        (∏ a : Fin s, mTau (seqDeg a α)) *
          Real.exp (((k n : ℝ) / (n : ℕ)) * (absMoment ξ P 4 - 1) *
            ∑ a : Fin s, ((seqDeg a α).choose 2 : ℝ)))
      Filter.atTop
      (nhds (∑ s ∈ Finset.Icc 1 p, c ^ s * ∑ α ∈ leadingCanonicalSeqFinset s p,
        (∏ a : Fin s, mTau (seqDeg a α)) *
          Real.exp (d * (absMoment ξ P 4 - 1) *
            ∑ a : Fin s, ((seqDeg a α).choose 2 : ℝ)))) :=
    tendsto_finsetSum _ fun s _ ↦ Tendsto.const_mul (c ^ s) <|
      tendsto_finsetSum _ fun α _ ↦ Tendsto.const_mul _ <|
        ((hk.mul_const (absMoment ξ P 4 - 1)).mul_const _).rexp
  simpa only [sub_add_cancel, zero_add] using hsub.add hexp_lim

private lemma two_mul_choose_two_cast (m : ℕ) :
    2 * (m.choose 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ m 1, Nat.choose_one_right, Nat.cast_add, Nat.cast_succ]
    linarith

private lemma sum_choose_two_le_choose_two_sub_pred {s p : ℕ} (hs : 2 ≤ s) {α : Fin p → Fin s}
    (hα : α ∈ canonicalSeqFinset s p) :
    (∑ a : Fin s, ((seqDeg a α).choose 2 : ℝ)) ≤ (p.choose 2 : ℝ) - ((p - 1 : ℕ) : ℝ) := by
  have hp2 : 2 ≤ p := hs.trans (le_of_mem_canonicalSeqFinset hα)
  let a₀ : Fin s := ⟨0, by omega⟩
  have hd₀_ge1 : 1 ≤ seqDeg a₀ α :=
    (Finset.mem_Icc.mp (mem_Icc_seqDeg_of_mem_canonicalSeqFinset hα a₀)).1
  have hrest_ge1 : 1 ≤ ∑ a ∈ Finset.univ.erase a₀, seqDeg a α := by
    let a₁ : Fin s := ⟨1, by omega⟩
    have ha₁_ne : a₁ ≠ a₀ := fun h ↦ by have := congrArg Fin.val h; dsimp [a₁, a₀] at this; omega
    have ha₁_er : a₁ ∈ (Finset.univ : Finset (Fin s)).erase a₀ :=
      Finset.mem_erase.mpr ⟨ha₁_ne, Finset.mem_univ a₁⟩
    exact (Finset.mem_Icc.mp (mem_Icc_seqDeg_of_mem_canonicalSeqFinset hα a₁)).1.trans
      (Finset.single_le_sum (f := fun a ↦ seqDeg a α) (fun _ _ ↦ Nat.zero_le _) ha₁_er)
  have htot := sum_seqDeg_eq α
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)] at htot
  let d₀ := seqDeg a₀ α
  let r₀ := ∑ a ∈ Finset.univ.erase a₀, seqDeg a α
  have hdr_eq : d₀ + r₀ = p := htot
  have hsum_er_le : (∑ a ∈ Finset.univ.erase a₀, ((seqDeg a α).choose 2 : ℝ)) ≤
      (r₀.choose 2 : ℝ) := by
    have hsq_le : (∑ a ∈ Finset.univ.erase a₀, (seqDeg a α : ℝ) ^ 2) ≤ (r₀ : ℝ) ^ 2 := by
      have hnat_sq : ∀ S : Finset (Fin s),
          (∑ a ∈ S, seqDeg a α ^ 2) ≤ (∑ a ∈ S, seqDeg a α) ^ 2 := by
        intro S; induction S using Finset.induction with
        | empty => simp
        | insert x T hx ih =>
          rw [Finset.sum_insert hx, Finset.sum_insert hx]
          have hadd : (seqDeg x α + ∑ a ∈ T, seqDeg a α) ^ 2 =
              seqDeg x α ^ 2 + (∑ a ∈ T, seqDeg a α) ^ 2 +
                2 * seqDeg x α * ∑ a ∈ T, seqDeg a α := by ring
          omega
      exact_mod_cast hnat_sq (Finset.univ.erase a₀)
    have hsum_lin : (∑ a ∈ Finset.univ.erase a₀, (seqDeg a α : ℝ)) = (r₀ : ℝ) := by
      dsimp only [r₀]; exact (Nat.cast_sum _ _).symm
    have h1 : 2 * (∑ a ∈ Finset.univ.erase a₀, ((seqDeg a α).choose 2 : ℝ)) =
        (∑ a ∈ Finset.univ.erase a₀, (seqDeg a α : ℝ) ^ 2) - (r₀ : ℝ) := by
      rw [Finset.mul_sum, ← hsum_lin, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by linarith [two_mul_choose_two_cast (seqDeg a α)]
    linarith [two_mul_choose_two_cast r₀]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)]
  change (d₀.choose 2 : ℝ) + ∑ a ∈ Finset.univ.erase a₀, ((seqDeg a α).choose 2 : ℝ) ≤ _
  have hd_cast : (1 : ℝ) ≤ (d₀ : ℝ) := by exact_mod_cast hd₀_ge1
  have hr_cast : (1 : ℝ) ≤ (r₀ : ℝ) := by exact_mod_cast hrest_ge1
  have hp_cast : (d₀ : ℝ) + (r₀ : ℝ) = (p : ℝ) := by exact_mod_cast hdr_eq
  have hp1_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  nlinarith [two_mul_choose_two_cast d₀, two_mul_choose_two_cast r₀, two_mul_choose_two_cast p]

/-- Superlinear-$k$ dominant-term ratio limit: when
$m_4 > 1$, $p \ge 2$, and $k(n) / n \to \infty$, `normalizedMomentMainTerm` is asymptotically
equivalent to the $s = 1$ singleton contribution $c\, m_p^{(\tau)} (H_n(p) / n^p)^{k(n)}$. -/
theorem tendsto_normalizedMomentMainTerm_div_dominant_of_tendsto_atTop {Ω : Type*}
    [MeasurableSpace Ω] {ξ : Ω → ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hξ : IsAdmissibleBaseEntry ξ P) (hm4 : 1 < absMoment ξ P 4) {c : ℝ} (hc : 0 < c)
    {τ mTau : ℕ → ℝ} (hτ : IsConvergentWeightSeq τ mTau) {k : ℕ+ → ℕ} {p : ℕ} (hp : 2 ≤ p)
    (hkn : Filter.Tendsto (fun n : ℕ+ ↦ (k n : ℝ) / (n : ℕ)) Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n : ℕ+ ↦
      normalizedMomentMainTerm (absMoment ξ P) mTau c (n : ℕ) (k n) p /
        (c * mTau p * (normMomentSum (absMoment ξ P) (n : ℕ) p / ((n : ℕ) : ℝ) ^ p) ^ k n))
      Filter.atTop (nhds 1) := by
  have hp1 : 1 ≤ p := by omega
  obtain ⟨C₁, _, hC₁⟩ := exists_abs_sum_log_normMomentSum_sub_le hξ hp1
  obtain ⟨C₂, _, hC₂⟩ := exists_abs_log_normMomentSum_div_pow_sub_le hξ hp1
  let dom : ℕ+ → ℝ := fun n ↦
    c * mTau p * (normMomentSum (absMoment ξ P) (n : ℕ) p / ((n : ℕ) : ℝ) ^ p) ^ k n
  have hdom_pos : ∀ n : ℕ+, 0 < dom n := fun n ↦
    mul_pos (mul_pos hc (hτ.limit_pos p hp1))
      (pow_pos (zero_lt_one.trans_le (one_le_normMomentSum_div_pow hξ n.pos p)) (k n))
  have hsplit_Icc : Finset.Icc 1 p = insert 1 (Finset.Icc 2 p) := by
    ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hrw : (fun n : ℕ+ ↦ normalizedMomentMainTerm (absMoment ξ P) mTau c (n : ℕ) (k n) p /
      dom n) = fun n : ℕ+ ↦ 1 + ∑ s ∈ Finset.Icc 2 p, (c ^ s / (c * mTau p)) *
        ∑ α ∈ leadingCanonicalSeqFinset s p, (∏ a : Fin s, mTau (seqDeg a α)) *
          ((∏ a : Fin s, normMomentSum (absMoment ξ P) (n : ℕ) (seqDeg a α) /
              ((n : ℕ) : ℝ) ^ seqDeg a α) /
            (normMomentSum (absMoment ξ P) (n : ℕ) p / ((n : ℕ) : ℝ) ^ p)) ^ k n := by
    ext n
    rw [normalizedMomentMainTerm_def, hsplit_Icc, Finset.sum_insert (by simp), add_div]
    have h1_eq : (c ^ 1 * ∑ α ∈ leadingCanonicalSeqFinset 1 p,
        (∏ a : Fin 1, mTau (seqDeg a α)) *
          (∏ a : Fin 1, normMomentSum (absMoment ξ P) (n : ℕ) (seqDeg a α) /
            ((n : ℕ) : ℝ) ^ seqDeg a α) ^ k n) = dom n := by
      rw [pow_one, leadingCanonicalSeqFinset_one_eq_singleton hp1, Finset.sum_singleton]
      simp [dom, seqDeg_constZeroSeq, mul_assoc]
    rw [h1_eq, div_self (hdom_pos n).ne']; congr 1
    dsimp only [dom]; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    let D_pow : ℝ := (normMomentSum (absMoment ξ P) (n : ℕ) p / ((n : ℕ) : ℝ) ^ p) ^ k n
    change (c ^ s * ∑ α ∈ leadingCanonicalSeqFinset s p,
        (∏ a : Fin s, mTau (seqDeg a α)) *
          (∏ a : Fin s, normMomentSum (absMoment ξ P) (n : ℕ) (seqDeg a α) /
            ((n : ℕ) : ℝ) ^ seqDeg a α) ^ k n) / (c * mTau p * D_pow) =
      (c ^ s / (c * mTau p)) * ∑ α ∈ leadingCanonicalSeqFinset s p,
        (∏ a : Fin s, mTau (seqDeg a α)) *
          ((∏ a : Fin s, normMomentSum (absMoment ξ P) (n : ℕ) (seqDeg a α) /
              ((n : ℕ) : ℝ) ^ seqDeg a α) /
            (normMomentSum (absMoment ξ P) (n : ℕ) p / ((n : ℕ) : ℝ) ^ p)) ^ k n
    rw [Finset.mul_sum (leadingCanonicalSeqFinset s p), Finset.sum_div,
      Finset.mul_sum (leadingCanonicalSeqFinset s p)]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [div_pow]
    change (c ^ s * ((∏ a : Fin s, mTau (seqDeg a α)) *
        (∏ a : Fin s, normMomentSum (absMoment ξ P) (n : ℕ) (seqDeg a α) /
          ((n : ℕ) : ℝ) ^ seqDeg a α) ^ k n)) / (c * mTau p * D_pow) =
      (c ^ s / (c * mTau p)) * ((∏ a : Fin s, mTau (seqDeg a α)) *
        ((∏ a : Fin s, normMomentSum (absMoment ξ P) (n : ℕ) (seqDeg a α) /
          ((n : ℕ) : ℝ) ^ seqDeg a α) ^ k n / D_pow))
    ring
  rw [hrw]
  suffices htail : Filter.Tendsto (fun n : ℕ+ ↦ ∑ s ∈ Finset.Icc 2 p, (c ^ s / (c * mTau p)) *
      ∑ α ∈ leadingCanonicalSeqFinset s p, (∏ a : Fin s, mTau (seqDeg a α)) *
        ((∏ a : Fin s, normMomentSum (absMoment ξ P) (n : ℕ) (seqDeg a α) /
            ((n : ℕ) : ℝ) ^ seqDeg a α) /
          (normMomentSum (absMoment ξ P) (n : ℕ) p / ((n : ℕ) : ℝ) ^ p)) ^ k n)
      Filter.atTop (nhds 0) by
    simpa only [add_zero] using tendsto_const_nhds.add htail
  rw [show (0 : ℝ) = ∑ s ∈ Finset.Icc 2 p, (c ^ s / (c * mTau p)) *
      ∑ _α ∈ leadingCanonicalSeqFinset s p, (0 : ℝ) by simp]
  refine tendsto_finsetSum (Finset.Icc 2 p) fun s hs ↦ Tendsto.const_mul _ <|
    tendsto_finsetSum (leadingCanonicalSeqFinset s p) fun α hα ↦ ?_
  obtain ⟨hs2, hsp⟩ := Finset.mem_Icc.mp hs
  have hcan := leadingCanonicalSeqFinset_subset_canonicalSeqFinset s p hα
  suffices hrat : Filter.Tendsto (fun n : ℕ+ ↦
      ((∏ a : Fin s, normMomentSum (absMoment ξ P) (n : ℕ) (seqDeg a α) /
          ((n : ℕ) : ℝ) ^ seqDeg a α) /
        (normMomentSum (absMoment ξ P) (n : ℕ) p / ((n : ℕ) : ℝ) ^ p)) ^ k n)
      Filter.atTop (nhds 0) by
    simpa only [mul_zero] using hrat.const_mul (∏ a : Fin s, mTau (seqDeg a α))
  let δ : ℝ := (absMoment ξ P 4 - 1) * ((p - 1 : ℕ) : ℝ) / 2
  have hm4_pos : 0 < absMoment ξ P 4 - 1 := sub_pos.mpr hm4
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    have hp_sub_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p - 1)
    positivity
  have hexp_zero : Filter.Tendsto
      (fun n : ℕ+ ↦ Real.exp (-δ * ((k n : ℝ) / (n : ℕ)))) Filter.atTop (nhds 0) :=
    (Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp
      (hkn.const_mul_atTop hδ_pos))).congr fun _ ↦ by simp [neg_mul]
  let N₀ : ℕ := Nat.ceil ((C₁ + C₂) / δ) + 1
  have hev_N₀ : ∀ᶠ n : ℕ+ in Filter.atTop, N₀ ≤ (n : ℕ) :=
    Filter.eventually_atTop.mpr ⟨⟨N₀, by positivity⟩, fun n hn ↦ Subtype.coe_le_coe.mpr hn⟩
  refine squeeze_zero' (Filter.Eventually.of_forall fun n ↦ pow_nonneg (div_nonneg
    (Finset.prod_nonneg fun a _ ↦ zero_le_one.trans (one_le_normMomentSum_div_pow hξ n.pos _))
    (zero_le_one.trans (one_le_normMomentSum_div_pow hξ n.pos p))) (k n))
    (hev_N₀.mono fun n hnN ↦ ?_) hexp_zero
  have hn_pos : (0 : ℝ) < ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
  have hu_pos : ∀ a : Fin s,
      0 < normMomentSum (absMoment ξ P) (n : ℕ) (seqDeg a α) / ((n : ℕ) : ℝ) ^ seqDeg a α :=
    fun _ ↦ zero_lt_one.trans_le (one_le_normMomentSum_div_pow hξ n.pos _)
  have hv_pos : 0 < normMomentSum (absMoment ξ P) (n : ℕ) p / ((n : ℕ) : ℝ) ^ p :=
    zero_lt_one.trans_le (one_le_normMomentSum_div_pow hξ n.pos p)
  have hprod_pos : 0 < ∏ a : Fin s,
      normMomentSum (absMoment ξ P) (n : ℕ) (seqDeg a α) / ((n : ℕ) : ℝ) ^ seqDeg a α :=
    Finset.prod_pos fun a _ ↦ hu_pos a
  rw [← Real.exp_log (div_pos hprod_pos hv_pos), ← Real.exp_nat_mul,
    Real.log_div hprod_pos.ne' hv_pos.ne', Real.log_prod fun a _ ↦ (hu_pos a).ne']
  apply Real.exp_le_exp.mpr
  have hb1 := hC₁ n.pos s (Finset.mem_Icc.mpr ⟨by omega, hsp⟩) α hcan
  have hb2 := hC₂ (n : ℕ) n.pos
  have hch_le := sum_choose_two_le_choose_two_sub_pred hs2 hcan
  have hC_div_le : (C₁ + C₂) / ((n : ℕ) : ℝ) ≤ δ := by
    have hN_gt : (C₁ + C₂) / δ ≤ ((n : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans
        ((by dsimp only [N₀]; exact_mod_cast Nat.le_succ _ : _ ≤ (N₀ : ℝ)).trans
          (by exact_mod_cast hnN))
    exact (div_le_iff₀ hn_pos).mpr
      (((div_le_iff₀ hδ_pos).mp hN_gt).trans_eq (mul_comm ((n : ℕ) : ℝ) δ))
  have hlog_diff_le :
      (∑ a : Fin s, Real.log (normMomentSum (absMoment ξ P) (n : ℕ) (seqDeg a α) /
          ((n : ℕ) : ℝ) ^ seqDeg a α)) -
        Real.log (normMomentSum (absMoment ξ P) (n : ℕ) p / ((n : ℕ) : ℝ) ^ p) ≤
      -δ / ((n : ℕ) : ℝ) := by
    let L₁ := ∑ a : Fin s, Real.log (normMomentSum (absMoment ξ P) (n : ℕ) (seqDeg a α) /
      ((n : ℕ) : ℝ) ^ seqDeg a α)
    let L₂ := Real.log (normMomentSum (absMoment ξ P) (n : ℕ) p / ((n : ℕ) : ℝ) ^ p)
    have hL₁ : L₁ ≤ ((absMoment ξ P 4 - 1) / ((n : ℕ) : ℝ)) *
        (∑ a : Fin s, ((seqDeg a α).choose 2 : ℝ)) + C₁ / ((n : ℕ) : ℝ) ^ 2 := by
      linarith [(le_abs_self _).trans hb1]
    have hL₂ : (p.choose 2 : ℝ) * (absMoment ξ P 4 - 1) / ((n : ℕ) : ℝ) -
        C₂ / ((n : ℕ) : ℝ) ^ 2 ≤ L₂ := by linarith [(neg_le_abs _).trans hb2]
    have hmain_le : ((absMoment ξ P 4 - 1) / ((n : ℕ) : ℝ)) *
        (∑ a : Fin s, ((seqDeg a α).choose 2 : ℝ)) -
        (p.choose 2 : ℝ) * (absMoment ξ P 4 - 1) / ((n : ℕ) : ℝ) ≤ -(2 * δ) / ((n : ℕ) : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hch_le (div_nonneg hm4_pos.le hn_pos.le)
      have hrew1 : ((absMoment ξ P 4 - 1) / ((n : ℕ) : ℝ)) *
          ((p.choose 2 : ℝ) - ((p - 1 : ℕ) : ℝ)) -
          (p.choose 2 : ℝ) * (absMoment ξ P 4 - 1) / ((n : ℕ) : ℝ) =
          -(2 * δ) / ((n : ℕ) : ℝ) := by dsimp only [δ]; ring
      linarith
    have herr_le : (C₁ + C₂) / ((n : ℕ) : ℝ) ^ 2 ≤ δ / ((n : ℕ) : ℝ) := by
      rw [sq, ← div_div]; exact div_le_div_of_nonneg_right hC_div_le hn_pos.le
    have hadd_div : C₁ / ((n : ℕ) : ℝ) ^ 2 + C₂ / ((n : ℕ) : ℝ) ^ 2 =
        (C₁ + C₂) / ((n : ℕ) : ℝ) ^ 2 := (add_div _ _ _).symm
    have hsub_div : -(2 * δ) / ((n : ℕ) : ℝ) + δ / ((n : ℕ) : ℝ) = -δ / ((n : ℕ) : ℝ) := by ring
    change L₁ - L₂ ≤ -δ / ((n : ℕ) : ℝ); linarith
  exact (mul_le_mul_of_nonneg_left hlog_diff_le (Nat.cast_nonneg _)).trans_eq (by ring)

/-- Exponential expansion `(H_n(p) / n^p)^{k(n)} = exp((binom(p, 2) (m_4 - 1) + r(n)) (k(n) / n))`
with $r(n) = O(n^{-1})$. -/
theorem exists_isBigO_inv_nat_exp_normMomentSum_div_pow {Ω : Type*} [MeasurableSpace Ω]
    {ξ : Ω → ℂ} {P : Measure Ω} [IsProbabilityMeasure P] (hξ : IsAdmissibleBaseEntry ξ P)
    {p : ℕ} (hp : 1 ≤ p) :
    ∃ r : ℕ+ → ℝ,
      (r =O[Filter.atTop] fun n : ℕ+ ↦ 1 / ((n : ℕ) : ℝ)) ∧
        ∀ (n : ℕ+) (k : ℕ+ → ℕ),
          (normMomentSum (absMoment ξ P) (n : ℕ) p / ((n : ℕ) : ℝ) ^ p) ^ k n =
            Real.exp (((p.choose 2 : ℝ) * (absMoment ξ P 4 - 1) + r n) *
              ((k n : ℝ) / (n : ℕ))) := by
  obtain ⟨C, _, hC⟩ := exists_abs_log_normMomentSum_div_pow_sub_le hξ hp
  let r : ℕ+ → ℝ := fun n ↦
    ((n : ℕ) : ℝ) * Real.log (normMomentSum (absMoment ξ P) (n : ℕ) p / ((n : ℕ) : ℝ) ^ p) -
      (p.choose 2 : ℝ) * (absMoment ξ P 4 - 1)
  refine ⟨r, Asymptotics.IsBigO.of_bound C (Filter.Eventually.of_forall fun n ↦ ?_), fun n k ↦ ?_⟩
  · have hn_pos : (0 : ℝ) < ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    have h := mul_le_mul_of_nonneg_left (hC (n : ℕ) n.pos) hn_pos.le
    have hlhs : ((n : ℕ) : ℝ) *
        |Real.log (normMomentSum (absMoment ξ P) (n : ℕ) p / ((n : ℕ) : ℝ) ^ p) -
          (p.choose 2 : ℝ) * (absMoment ξ P 4 - 1) / ((n : ℕ) : ℝ)| = |r n| := by
      have heq_in : ((n : ℕ) : ℝ) *
          (Real.log (normMomentSum (absMoment ξ P) (n : ℕ) p / ((n : ℕ) : ℝ) ^ p) -
            (p.choose 2 : ℝ) * (absMoment ξ P 4 - 1) / ((n : ℕ) : ℝ)) = r n := by
        dsimp only [r]; field_simp [hn_pos.ne']
      rw [← heq_in, abs_mul, abs_of_pos hn_pos]
    have hrhs : ((n : ℕ) : ℝ) * (C / ((n : ℕ) : ℝ) ^ 2) = C * (1 / ((n : ℕ) : ℝ)) := by
      rw [sq]; field_simp [hn_pos.ne']
    linarith
  · have hn_pos : (0 : ℝ) < ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
    have hpos : 0 < normMomentSum (absMoment ξ P) (n : ℕ) p / ((n : ℕ) : ℝ) ^ p :=
      zero_lt_one.trans_le (one_le_normMomentSum_div_pow hξ n.pos p)
    rw [← Real.exp_log hpos, ← Real.exp_nat_mul]
    congr 1; dsimp only [r]; field_simp [hn_pos.ne']; ring

end LimitingMomentsAndRegimes

/-! ### Section 6.4: PSD Cauchy--Schwarz Trace-Ratio Monotonicity -/

/-- Cauchy--Schwarz monotonicity of consecutive trace ratios for positive semidefinite complex
matrices: for $p \ge 1$ with positive denominators,
$\mathrm{Re}\,\mathrm{Tr}(A^p) / \mathrm{Re}\,\mathrm{Tr}(A^{p-1}) \le
\mathrm{Re}\,\mathrm{Tr}(A^{p+1}) / \mathrm{Re}\,\mathrm{Tr}(A^p)$. -/
theorem div_re_trace_pow_le_div_re_trace_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) {p : ℕ} (hp : 1 ≤ p)
    (h1 : 0 < ((A ^ (p - 1)).trace).re) (h2 : 0 < ((A ^ p).trace).re) :
    ((A ^ p).trace).re / ((A ^ (p - 1)).trace).re ≤
      ((A ^ (p + 1)).trace).re / ((A ^ p).trace).re := by
  have htr_eq : ∀ q : ℕ, ((A ^ q).trace).re = ∑ i : ι, (hA.isHermitian.eigenvalues i) ^ q :=
    fun q ↦ by
      rw [hA.isHermitian.trace_pow_eq_sum_eigenvalues_pow, Complex.re_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← RCLike.ofReal_pow]; rfl
  let f : ι → ℝ := fun i ↦ Real.sqrt ((hA.isHermitian.eigenvalues i) ^ (p - 1))
  let g : ι → ℝ := fun i ↦ Real.sqrt ((hA.isHermitian.eigenvalues i) ^ (p + 1))
  have hfg : ∀ i : ι, f i * g i = (hA.isHermitian.eigenvalues i) ^ p := fun i ↦ by
    have hev := hA.eigenvalues_nonneg i
    dsimp only [f, g]
    rw [← Real.sqrt_mul (pow_nonneg hev _), ← pow_add,
      show (p - 1) + (p + 1) = 2 * p by omega, pow_mul', Real.sqrt_sq (pow_nonneg hev p)]
  have hf2 : ∀ i : ι, f i ^ 2 = (hA.isHermitian.eigenvalues i) ^ (p - 1) := fun i ↦
    Real.sq_sqrt (pow_nonneg (hA.eigenvalues_nonneg i) _)
  have hg2 : ∀ i : ι, g i ^ 2 = (hA.isHermitian.eigenvalues i) ^ (p + 1) := fun i ↦
    Real.sq_sqrt (pow_nonneg (hA.eigenvalues_nonneg i) _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) f g
  simp_rw [hfg, hf2, hg2, ← htr_eq] at hcs
  rw [div_le_div_iff₀ h1 h2]
  linarith [sq (((A ^ p).trace).re)]


/-- Specialization of `div_re_trace_pow_le_div_re_trace_pow` to the normalized
tensor sample covariance matrix $\widetilde{M}_{n,k,m}$ for nonnegative weights and $p \ge 2$. -/
theorem div_re_trace_normalizedTensorSampleCov_pow_mono {n k m p : ℕ} {τ : ℕ → ℝ}
    (hτ : ∀ j < m, 0 ≤ τ j) (y : Fin m → Fin k → Fin n → ℂ) (hp : 2 ≤ p)
    (h1 : 0 < ((normalizedTensorSampleCov τ y ^ (p - 1)).trace).re)
    (h2 : 0 < ((normalizedTensorSampleCov τ y ^ p).trace).re) :
    ((normalizedTensorSampleCov τ y ^ p).trace).re /
        ((normalizedTensorSampleCov τ y ^ (p - 1)).trace).re ≤
      ((normalizedTensorSampleCov τ y ^ (p + 1)).trace).re /
        ((normalizedTensorSampleCov τ y ^ p).trace).re :=
  div_re_trace_pow_le_div_re_trace_pow
    (posSemidef_normalizedTensorSampleCov hτ y) (by omega) h1 h2

end Papers.arxiv_2610_33687
