module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergi Burniol Clotet, Françoise Dal'Bo,
   Sergio Herrero Vila, "Bellis strong stable sets on infinite hyperbolic surfaces",
   arXiv:2604.02649, https://arxiv.org/abs/2604.02649. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_02649.Appendix
public import Papers.arxiv_2604_02649.Defs
public import Papers.arxiv_2604_02649.SchottkyWitness
public import Papers.arxiv_2604_02649.Winding
public import Papers.arxiv_2604_02649.WindingSequences

import Mathlib.Analysis.SpecificLimits.Basic
import Papers.arxiv_2604_02649.NestedSequence
import Papers.arxiv_2604_02649.WindingBound

/-!
# Bellis Strong Stable Sets: Main Theorem and Non-Vacuity Witness

Formalizes Subsections 4.2–4.3, the Main Theorem, and the Schottky witness of
Burniol Clotet, Dal'Bo, and Herrero Vila (`arXiv:2604.02649`):

* `IsNestedSequence.subseq`, `AdmissibleSubseq`, `exists_admissibleSubseq`,
  `uncountable_admissibleSubseq` (Remark lines 1472–1475).
* `prop_lema_clave` (Prop. 13, , lines 1307–1469).
* `wAlpha_mem_strongStableSet`, `uncountable_wAlpha_forwardEndpoint`, and
  `main_theorem_of_isNestedSequence` (Subsection 4.3, , lines 1481–1611).
* `conjUnitTangentEquiv`, `main_theorem` (, lines 147–153), `main_theorem_distTwo`
  (via Theorem 14), and `main_theorem_schottky_witness`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_02649

open Filter Metric MulAction Set Topology UpperHalfPlane
open scoped MatrixGroups OnePoint Pointwise Real
open TauCeti.UpperHalfPlane (IsHyperbolic attractingFixedPoint geodesicLine hyperbolicAxis
  isHyperbolic_conj repellingFixedPoint smul_geodesicLine translationLength)

/-! ### 1. Subsequences of Nested Sequences and Admissible Subsequences -/

/-- A strictly monotone subsequence of a nested sequence is again a nested sequence. -/
@[expose] def IsNestedSequence.subseq {γ : ℕ → PSL(2, ℝ)} (hγ : IsNestedSequence γ)
    {p : ℕ → ℕ} (hp : StrictMono p) : IsNestedSequence (γ ∘ p) where
  hyperbolic n := hγ.hyperbolic (p n)
  discrete_closure := by
    let G := Subgroup.closure (Set.range γ)
    let H := Subgroup.closure (Set.range (γ ∘ p))
    have : DiscreteTopology G := hγ.discrete_closure
    let ι : H → G := fun x ↦ ⟨x.1, Subgroup.closure_mono
      (by rintro _ ⟨n, rfl⟩; exact ⟨p n, rfl⟩) x.2⟩
    have hι : Function.Injective ι :=
      fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : G → PSL(2, ℝ)) h)
    rw [discreteTopology_iff_isOpen_singleton]; intro x
    rw [← show ι ⁻¹' {ι x} = {x} by ext y; simp [hι.eq_iff]]
    exact (isOpen_discrete {ι x}).preimage (continuous_subtype_val.subtype_mk _)
  attractingReal n := hγ.attractingReal (p n)
  attractingReal_pos n := hγ.attractingReal_pos (p n)
  attractingFixedPoint_eq n := hγ.attractingFixedPoint_eq (p n)
  attractingReal_strictMono := hγ.attractingReal_strictMono.comp hp
  repellingReal n := hγ.repellingReal (p n)
  repellingReal_neg n := hγ.repellingReal_neg (p n)
  repellingFixedPoint_eq n := hγ.repellingFixedPoint_eq (p n)
  repellingReal_strictAnti := hγ.repellingReal_strictAnti.comp_strictMono hp
  crossingTime n := hγ.crossingTime (p n)
  crossingTime_pos n := hγ.crossingTime_pos (p n)
  crossingTime_mem_axis n := hγ.crossingTime_mem_axis (p n)
  translationLength_strictAnti := hγ.translationLength_strictAnti.comp_strictMono hp
  translationLength_tendsto := hγ.translationLength_tendsto.comp hp.tendsto_atTop

/-- Strictly increasing index sequences with $\ell(\gamma_{p_n}) \le 2^{-(2n+3)}$. -/
@[expose] def AdmissibleSubseq {γ : ℕ → PSL(2, ℝ)} (hγ : IsNestedSequence γ) : Set (ℕ → ℕ) :=
  {p : ℕ → ℕ |
    StrictMono p ∧ ∀ n : ℕ, translationLength (hγ.hyperbolic (p n)) ≤ 1 / (2 : ℝ) ^ (2 * n + 3)}

/-- Definitional unfolding of `AdmissibleSubseq`. -/
theorem admissibleSubseq_def {γ : ℕ → PSL(2, ℝ)} (hγ : IsNestedSequence γ) :
    AdmissibleSubseq hγ = {p : ℕ → ℕ | StrictMono p ∧
      ∀ n : ℕ, translationLength (hγ.hyperbolic (p n)) ≤ 1 / (2 : ℝ) ^ (2 * n + 3)} := rfl

/-- Membership characterization of `AdmissibleSubseq`. -/
@[simp, grind =]
theorem mem_admissibleSubseq_iff {γ : ℕ → PSL(2, ℝ)} (hγ : IsNestedSequence γ) (p : ℕ → ℕ) :
    p ∈ AdmissibleSubseq hγ ↔ StrictMono p ∧
      ∀ n : ℕ, translationLength (hγ.hyperbolic (p n)) ≤ 1 / (2 : ℝ) ^ (2 * n + 3) :=
  Iff.rfl

private theorem exists_index_len_le {γ : ℕ → PSL(2, ℝ)} (hγ : IsNestedSequence γ) (n N : ℕ) :
    ∃ k : ℕ, N ≤ k ∧ translationLength (hγ.hyperbolic k) ≤ 1 / (2 : ℝ) ^ (2 * n + 3) := by
  obtain ⟨k, hk1, hk2⟩ := ((eventually_ge_atTop N).and
    ((tendsto_order.1 hγ.translationLength_tendsto).2 (1 / (2 : ℝ) ^ (2 * n + 3))
      (by positivity))).exists
  exact ⟨k, hk1, hk2.le⟩

/-- Every nested sequence admits an admissible subsequence satisfying
$\ell(\gamma_{p_n}) \le 2^{-(2n+3)}$ for all $n \ge 0$. -/
theorem exists_admissibleSubseq {γ : ℕ → PSL(2, ℝ)} (hγ : IsNestedSequence γ) :
    ∃ p : ℕ → ℕ, StrictMono p ∧
      ∀ n : ℕ, translationLength (hγ.hyperbolic (p n)) ≤ 1 / (2 : ℝ) ^ (2 * n + 3) := by
  let p : ℕ → ℕ := Nat.rec (exists_index_len_le hγ 0 0).choose fun n prev ↦
    (exists_index_len_le hγ (n + 1) (prev + 1)).choose
  refine ⟨p, strictMono_nat_of_lt_succ fun n ↦
    Nat.lt_of_succ_le (exists_index_len_le hγ (n + 1) (p n + 1)).choose_spec.1, fun n ↦
    n.casesOn (exists_index_len_le hγ 0 0).choose_spec.2 fun m ↦
      (exists_index_len_le hγ (m + 1) (p m + 1)).choose_spec.2⟩

private theorem not_countable_nat_to_bool : ¬ Countable (ℕ → Bool) := by
  intro _; obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨k, hk⟩ := hf fun n ↦ !(f n n)
  have hkk := congrFun hk k; cases hfk : f k k <;> simp [hfk] at hkk

/-- The set of admissible subsequences of any nested sequence is uncountable. -/
theorem uncountable_admissibleSubseq {γ : ℕ → PSL(2, ℝ)} (hγ : IsNestedSequence γ) :
    ¬ (AdmissibleSubseq hγ).Countable := by
  intro hcount
  obtain ⟨q, hq_mono, hq_len⟩ := exists_admissibleSubseq hγ
  let emb : (ℕ → Bool) → AdmissibleSubseq hγ := fun b ↦
    ⟨fun n ↦ q (2 * n + if b n then 1 else 0),
      (mem_admissibleSubseq_iff hγ _).mpr ⟨strictMono_nat_of_lt_succ fun n ↦
        hq_mono (by split_ifs <;> omega), fun n ↦ by
        have hle : n ≤ 2 * n + if b n then 1 else 0 := by split_ifs <;> omega
        rcases eq_or_lt_of_le hle with heq | hlt
        · rw [← heq]; exact hq_len n
        · exact (hγ.translationLength_strictAnti (hq_mono hlt)).le.trans (hq_len n)⟩⟩
  have hemb : Function.Injective emb := fun b₁ b₂ h ↦ funext fun n ↦ by
    have hinj := hq_mono.injective (congrFun (congrArg Subtype.val h) n)
    cases hb1 : b₁ n <;> cases hb2 : b₂ n <;> simp [hb1, hb2] at hinj <;> rfl
  have : Countable (AdmissibleSubseq hγ) := hcount.to_subtype
  exact not_countable_nat_to_bool hemb.countable

/-! ### 2. Uniform Ballmann-Distance Estimate Along Winding Approximants -/

/-- For an admissible nested sequence, the cumulative winding times satisfy $|r_n| \le 3$. -/
theorem abs_windingTimeSeq_le_three {α : ℕ → PSL(2, ℝ)} (hα : IsNestedSequence α)
    (hlen : ∀ n : ℕ, translationLength (hα.hyperbolic n) ≤ 1 / (2 : ℝ) ^ (2 * n + 3))
    (n : ℕ) : |windingTimeSeq α n| ≤ 3 := by
  have hrec : ∀ k : ℕ, |windingTimeSeq α k| ≤ 2 - (1 / 2 : ℝ) ^ k := by
    intro k; induction k with
    | zero => have h0 := (abs_windingTimeSeq_zero_le hα).trans (hlen 0); norm_num at h0 ⊢; linarith
    | succ k ih =>
      have hstep := (abs_windingTimeSeq_succ_sub_le hα k).trans (hlen (k + 1))
      have htri : |windingTimeSeq α (k + 1)| ≤
          |windingTimeSeq α k| + |windingTimeSeq α (k + 1) - windingTimeSeq α k| := by
        simpa [add_sub_cancel] using
          abs_add_le (windingTimeSeq α k) (windingTimeSeq α (k + 1) - windingTimeSeq α k)
      have hpow : (1 : ℝ) / (2 : ℝ) ^ (2 * (k + 1) + 3) ≤ (1 / 2 : ℝ) ^ (k + 1) := by
        rw [one_div_pow]
        exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
      have hstep2 : (1 / 2 : ℝ) ^ k = (1 / 2 : ℝ) ^ (k + 1) + (1 / 2 : ℝ) ^ (k + 1) := by
        rw [pow_succ]; ring
      linarith
  linarith [hrec n, (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n)]

private theorem surfDistOne_le_of_min_distOne_le (Γ : Subgroup PSL(2, ℝ))
    {γ : PSL(2, ℝ)} (hγ : γ ∈ Γ) {A B : PSL(2, ℝ)} {R : ℝ}
    (hmin : min (distOne A B) (distOne A (γ * B)) ≤ R) :
    surfDistOne Γ (surfProj Γ A) (surfProj Γ B) ≤ R := by
  rcases min_le_iff.mp hmin with h | h
  · exact (surfDistOne_le_distOne Γ A B).trans h
  · exact (surfDistOne_le_distOne_of_mem Γ hγ A B).trans h

private theorem one_le_sum_half_pow (n : ℕ) :
    1 ≤ ∑ k ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ k := by
  simpa using Finset.single_le_sum (f := fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) (fun _ _ ↦ by positivity)
    (Finset.mem_range.mpr (Nat.succ_pos n))

private theorem sum_half_pow_le_two (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ k ≤ 2 := by
  have hrec : ∀ m : ℕ, ∑ k ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ k = 2 - (1 / 2 : ℝ) ^ m := by
    intro m; induction m with
    | zero => norm_num
    | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [hrec]; linarith [(by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n)]

private theorem exists_time_horocycle_bound (Γ : Subgroup PSL(2, ℝ))
    {α : ℕ → PSL(2, ℝ)} (hsub : ∀ n : ℕ, α n ∈ Γ) (m n : ℕ) :
    ∃ t₀ : ℝ, 0 ≤ t₀ ∧ ∀ t ≥ t₀,
      surfDistOne Γ
        (surfGeodesicFlow Γ t (surfProj Γ (geodesicFlow (windingTimeSeq α n) (seqVector α n))))
        (surfGeodesicFlow Γ t (surfProj Γ tildeU0)) ≤ (1 / 2 : ℝ) ^ (m + 1) := by
  obtain ⟨s, hs⟩ := exists_horocycleFlow_eq_inv_betaProd_geodesicFlow α n
  have hlim : Tendsto (fun t : ℝ ↦ |s| * (Real.exp (-t) + Real.exp (-(t + 1)))) atTop (𝓝 0) := by
    have h1 := Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have h2 := Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id))
    simpa using tendsto_const_nhds.mul (h1.add h2)
  obtain ⟨t₁, ht₁⟩ :=
    eventually_atTop.1 ((tendsto_order.1 hlim).2 ((1 / 2 : ℝ) ^ (m + 1)) (by positivity))
  refine ⟨max 0 t₁, le_max_left 0 t₁, fun t ht ↦ ?_⟩
  have hvec : geodesicFlow (windingTimeSeq α n) (seqVector α n) =
      betaProd α n * horocycleFlow s tildeU0 := by rw [← hs, mul_inv_cancel_left]
  have hstep : surfProj Γ (geodesicFlow t (geodesicFlow (windingTimeSeq α n) (seqVector α n))) =
      surfProj Γ (geodesicFlow t (horocycleFlow s tildeU0)) := by
    rw [hvec, ← mul_geodesicFlow]
    exact surfProj_smul Γ ⟨betaProd α n, betaProd_mem_of_mem hsub n⟩ _
  rw [surfGeodesicFlow_surfProj, surfGeodesicFlow_surfProj, hstep]
  exact (surfDistOne_le_distOne Γ _ _).trans
    ((distOne_geodesicFlow_horocycleFlow_tildeU0_le t s).trans
      (ht₁ t ((le_max_right 0 t₁).trans ht)).le)

/-- Uniform Ballmann-distance estimate along the winding approximants $g_{r_n}(\tilde v_n)$
for an admissible nested sequence. -/
theorem prop_lema_clave (Γ : Subgroup PSL(2, ℝ)) {α : ℕ → PSL(2, ℝ)}
    (hα : IsNestedSequence α) (hsub : ∀ n : ℕ, α n ∈ Γ)
    (hlen : ∀ n : ℕ, translationLength (hα.hyperbolic n) ≤ 1 / (2 : ℝ) ^ (2 * n + 3)) :
    ∃ T : ℕ → ℝ, (∀ ℓ : ℕ, 3 ≤ T ℓ) ∧ ∀ n ℓ : ℕ, ∀ t ≥ T ℓ,
      surfDistOne Γ
        (surfGeodesicFlow Γ t (surfProj Γ (geodesicFlow (windingTimeSeq α n) (seqVector α n))))
        (surfGeodesicFlow Γ t (surfProj Γ tildeU0)) ≤
        (∑ k ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ k) * (1 / 2 : ℝ) ^ ℓ := by
  choose tBound _ htBound using fun m n ↦ exists_time_horocycle_bound Γ hsub m n
  let T : ℕ → ℝ := Nat.rec 3 fun m _ ↦
    max 3 ((Finset.range (m + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos m)⟩ (tBound m))
  have hT3 : ∀ ℓ : ℕ, 3 ≤ T ℓ := Nat.rec (le_refl 3) fun _ _ ↦ le_max_left _ _
  let u₀ := surfProj Γ tildeU0
  let approx (n : ℕ) := surfProj Γ (geodesicFlow (windingTimeSeq α n) (seqVector α n))
  have hbase (t : ℝ) (ht : 0 ≤ t) :
      surfDistOne Γ (surfGeodesicFlow Γ t (approx 0)) (surfGeodesicFlow Γ t u₀) ≤ 1 := by
    have h0 := hlen 0; norm_num at h0
    have hrhs : 8 * translationLength (hα.hyperbolic 0) ≤ 1 := by linarith
    have hmin := (key_proposition (hα.hyperbolic 0) ⟨hα.crossingTime 0,
      (hα.crossingTime_pos 0).le, hα.crossingTime_mem_axis 0⟩ t ht).trans hrhs
    rw [← windingTimeSeq_zero α, ← seqVector_zero_eq_wind α] at hmin
    dsimp only [approx, u₀]
    rw [surfGeodesicFlow_surfProj, surfGeodesicFlow_surfProj, ← geodesicFlow_add]
    exact surfDistOne_le_of_min_distOne_le Γ (hsub 0) hmin
  have hpartB (m : ℕ) (t : ℝ) (ht3 : 3 ≤ t) :
      surfDistOne Γ (surfGeodesicFlow Γ t (approx (m + 1)))
        (surfGeodesicFlow Γ t (approx m)) ≤ (1 / 2 : ℝ) ^ (2 * (m + 1)) := by
    let γm := betaProd α m * α (m + 1) * (betaProd α m)⁻¹
    have hγm_mem : γm ∈ Γ := Γ.mul_mem
      (Γ.mul_mem (betaProd_mem_of_mem hsub m) (hsub (m + 1)))
      (Γ.inv_mem (betaProd_mem_of_mem hsub m))
    have hγm_hyp : IsHyperbolic γm := isHyperbolic_conj (betaProd α m) (hα.hyperbolic (m + 1))
    obtain ⟨sc, hsc_pos, hsc_mem⟩ := exists_crossing_seqVector hα m
    have hs_nn : 0 ≤ t + windingTimeSeq α m := by
      linarith [(abs_le.mp (abs_windingTimeSeq_le_three hα hlen m)).1]
    have hrhs : 8 * translationLength hγm_hyp ≤ (1 / 2 : ℝ) ^ (2 * (m + 1)) := by
      rw [translationLength_conj]
      refine (mul_le_mul_of_nonneg_left (hlen (m + 1)) (by norm_num)).trans_eq ?_
      rw [pow_add, one_div_pow]; field_simp; ring
    have hmin := (key_proposition hγm_hyp ⟨sc, hsc_pos.le, hsc_mem⟩
      (t + windingTimeSeq α m) hs_nn).trans hrhs
    rw [← windingTimeSeq_succ_sub α m, ← seqVector_succ_eq_wind α m,
      show t + windingTimeSeq α m + (windingTimeSeq α (m + 1) - windingTimeSeq α m) =
        t + windingTimeSeq α (m + 1) by ring, geodesicFlow_add, geodesicFlow_add] at hmin
    dsimp only [approx]
    rw [surfGeodesicFlow_surfProj, surfGeodesicFlow_surfProj]
    exact surfDistOne_le_of_min_distOne_le Γ hγm_mem hmin
  have hpm : ∀ M : ℕ, ∀ n ≤ M, ∀ ℓ ≤ M, ∀ t ≥ T ℓ,
      surfDistOne Γ (surfGeodesicFlow Γ t (approx n)) (surfGeodesicFlow Γ t u₀) ≤
        (∑ k ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ k) * (1 / 2 : ℝ) ^ ℓ := by
    intro M; induction M with
    | zero =>
      intro n hn ℓ hℓ t ht
      obtain rfl := Nat.eq_zero_of_le_zero hn; obtain rfl := Nat.eq_zero_of_le_zero hℓ
      simpa using hbase t ((le_trans (by norm_num) (hT3 0)).trans ht)
    | succ M ih =>
      intro n hn ℓ hℓ t ht
      have hcase1 {k : ℕ} (hk : k ≤ M) (htM : T (M + 1) ≤ t) :
          surfDistOne Γ (surfGeodesicFlow Γ t (approx k)) (surfGeodesicFlow Γ t u₀) ≤
            (∑ j ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ j) * (1 / 2 : ℝ) ^ (M + 1) := by
        have hsup : tBound M k ≤ T (M + 1) :=
          (Finset.le_sup' (tBound M) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans
            (le_max_right _ _)
        exact (htBound M k t (hsup.trans htM)).trans
          (le_mul_of_one_le_left (by positivity) (one_le_sum_half_pow k))
      rcases Nat.le_succ_iff.mp hn with hnM | rfl
      · rcases Nat.le_succ_iff.mp hℓ with hℓM | rfl
        · exact ih n hnM ℓ hℓM t ht
        · exact hcase1 hnM ht
      · have hA : surfDistOne Γ (surfGeodesicFlow Γ t (approx M)) (surfGeodesicFlow Γ t u₀) ≤
            (∑ k ∈ Finset.range (M + 1), (1 / 2 : ℝ) ^ k) * (1 / 2 : ℝ) ^ ℓ := by
          rcases Nat.le_succ_iff.mp hℓ with hℓM | rfl
          · exact ih M (le_refl M) ℓ hℓM t ht
          · exact hcase1 (le_refl M) ht
        have hB := hpartB M t ((hT3 ℓ).trans ht)
        have hpow_le : (1 / 2 : ℝ) ^ (2 * (M + 1)) ≤ (1 / 2 : ℝ) ^ (M + 1) * (1 / 2 : ℝ) ^ ℓ := by
          rw [← pow_add]; exact pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
        have htri := surfDistOne_triangle Γ (surfGeodesicFlow Γ t (approx (M + 1)))
          (surfGeodesicFlow Γ t (approx M)) (surfGeodesicFlow Γ t u₀)
        have hsum_eq : (1 / 2 : ℝ) ^ (M + 1) * (1 / 2 : ℝ) ^ ℓ +
            (∑ k ∈ Finset.range (M + 1), (1 / 2 : ℝ) ^ k) * (1 / 2 : ℝ) ^ ℓ =
            (∑ k ∈ Finset.range (M + 1 + 1), (1 / 2 : ℝ) ^ k) * (1 / 2 : ℝ) ^ ℓ := by
          rw [Finset.sum_range_succ (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) (M + 1)]; ring
        linarith
  exact ⟨T, hT3, fun n ℓ t ht ↦ hpm (max n ℓ) n (le_max_left n ℓ) ℓ (le_max_right n ℓ) t ht⟩

/-! ### 3. Membership of `wAlpha` in `W^{ss}(u₀)` and Uncountability of `W(∞)` -/

private theorem continuous_distOne_geodesicFlow_left (t : ℝ) (w : PSL(2, ℝ)) :
    Continuous fun v : PSL(2, ℝ) ↦ distOne (geodesicFlow t w) (geodesicFlow t v) := by
  have hgeod (r : ℝ) : Continuous fun v : PSL(2, ℝ) ↦ geodesicLine (geodesicFlow t v) r := by
    rw [show (fun v : PSL(2, ℝ) ↦ geodesicLine (geodesicFlow t v) r) = fun v : PSL(2, ℝ) ↦
        (v * ((Matrix.SpecialLinearGroup.dilation t : SL(2, ℝ)) : PSL(2, ℝ))) •
          geodesicLine (1 : PSL(2, ℝ)) r by
      funext v; rw [geodesicFlow_def, ← mul_one (v * _), ← smul_geodesicLine, mul_one]]
    exact (continuous_id.mul continuous_const).smul continuous_const
  simp only [distOne_def]
  exact (continuous_const.dist (hgeod 0)).add (continuous_const.dist (hgeod 1))

/-- For any admissible nested sequence $(\alpha_n)_{n \ge 0}$, the limiting vector
$w_\alpha = \pi(\tilde w_\alpha)$ belongs to $W^{ss}(u_0)$. -/
theorem wAlpha_mem_strongStableSet (Γ : Subgroup PSL(2, ℝ)) {α : ℕ → PSL(2, ℝ)}
    (hα : IsNestedSequence α) (hsub : ∀ n : ℕ, α n ∈ Γ)
    (hlen : ∀ n : ℕ, translationLength (hα.hyperbolic n) ≤ 1 / (2 : ℝ) ^ (2 * n + 3)) :
    surfProj Γ (wAlpha hα) ∈ strongStableSet Γ (surfProj Γ tildeU0) := by
  rw [mem_strongStableSet_iff]
  obtain ⟨T, _, hT⟩ := prop_lema_clave Γ hα hsub hlen
  have htend_u := tendsto_geodesicFlow_seqVector hα fun n ↦ (hlen n).trans
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega)))
  have hbound : ∀ ℓ : ℕ, ∀ t ≥ T ℓ, surfDistOne Γ (surfGeodesicFlow Γ t (surfProj Γ tildeU0))
      (surfGeodesicFlow Γ t (surfProj Γ (wAlpha hα))) ≤ 2 * (1 / 2 : ℝ) ^ ℓ := by
    intro ℓ t ht; rw [surfDistOne_comm]
    have h0 :=
      (continuous_distOne_geodesicFlow_left t (wAlpha hα)).continuousAt.tendsto.comp htend_u
    rw [distOne_self] at h0
    refine ge_of_tendsto (by simpa only [zero_add] using h0.add tendsto_const_nhds)
      (Eventually.of_forall fun n ↦ ?_)
    have htri := surfDistOne_triangle Γ (surfGeodesicFlow Γ t (surfProj Γ (wAlpha hα)))
      (surfGeodesicFlow Γ t (surfProj Γ (geodesicFlow (windingTimeSeq α n) (seqVector α n))))
      (surfGeodesicFlow Γ t (surfProj Γ tildeU0))
    have h1 : surfDistOne Γ (surfGeodesicFlow Γ t (surfProj Γ (wAlpha hα)))
        (surfGeodesicFlow Γ t (surfProj Γ (geodesicFlow (windingTimeSeq α n) (seqVector α n)))) ≤
        distOne (geodesicFlow t (wAlpha hα))
          (geodesicFlow t (geodesicFlow (windingTimeSeq α n) (seqVector α n))) := by
      rw [surfGeodesicFlow_surfProj, surfGeodesicFlow_surfProj]; exact surfDistOne_le_distOne Γ _ _
    exact htri.trans (add_le_add h1 ((hT n ℓ t ht).trans
      (mul_le_mul_of_nonneg_right (sum_half_pow_le_two n) (by positivity))))
  have hlim : Tendsto (fun ℓ : ℕ ↦ 2 * (1 / 2 : ℝ) ^ ℓ) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨ℓ, hℓ⟩ := ((tendsto_order.1 hlim).2 ε hε).exists
  refine ⟨T ℓ, fun t ht ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (surfDistOne_nonneg Γ _ _)]
  exact (hbound ℓ t ht).trans_lt hℓ

private def exceedsPoint (z : OnePoint ℝ) (b : ℝ) : Prop :=
  ∀ u : ℝ, z = (u : OnePoint ℝ) → u < b

private theorem exists_index_len_exceeds {γ : ℕ → PSL(2, ℝ)} (hγ : IsNestedSequence γ)
    (n N : ℕ) (z : OnePoint ℝ) :
    ∃ k : ℕ, N ≤ k ∧ translationLength (hγ.hyperbolic k) ≤ 1 / (2 : ℝ) ^ (2 * n + 3) ∧
      exceedsPoint z (hγ.attractingReal k) := by
  have h1 := eventually_ge_atTop N
  have h2 := (tendsto_order.1 hγ.translationLength_tendsto).2 (1 / (2 : ℝ) ^ (2 * n + 3))
    (by positivity)
  induction z using OnePoint.rec with
  | infty =>
    obtain ⟨k, hk1, hk2⟩ := (h1.and h2).exists
    exact ⟨k, hk1, hk2.le, fun u hu ↦ by simp at hu⟩
  | coe u =>
    obtain ⟨k, hk1, hk2, hk3⟩ :=
      (h1.and (h2.and (Filter.tendsto_atTop.1 (tendsto_attractingReal_atTop hγ) (u + 1)))).exists
    exact ⟨k, hk1, hk2.le, fun u' hu' ↦ by obtain rfl := OnePoint.coe_injective hu'; linarith⟩

/-- The set $W(\infty) = \{\tilde w_\alpha(+\infty) : \alpha \in \Sigma\}$ of limiting forward
ideal endpoints is uncountable. -/
theorem uncountable_wAlpha_forwardEndpoint {γ : ℕ → PSL(2, ℝ)} (hγ : IsNestedSequence γ) :
    ¬ ({x : OnePoint ℝ |
        ∃ p : AdmissibleSubseq hγ, (vAlphaReal (hγ.subseq p.2.1) : OnePoint ℝ) = x}).Countable := by
  intro hcount
  let W : Set (OnePoint ℝ) :=
    {x : OnePoint ℝ | ∃ p : AdmissibleSubseq hγ, (vAlphaReal (hγ.subseq p.2.1) : OnePoint ℝ) = x}
  obtain ⟨p₀, hp₀_mono, hp₀_len⟩ := exists_admissibleSubseq hγ
  have : Nonempty W := Set.Nonempty.to_subtype
    ⟨(vAlphaReal (hγ.subseq hp₀_mono) : OnePoint ℝ), ⟨⟨p₀, hp₀_mono, hp₀_len⟩, rfl⟩⟩
  have : Countable W := hcount.to_subtype
  obtain ⟨f, hf⟩ := exists_surjective_nat W
  let x : ℕ → OnePoint ℝ := fun i ↦ (f i).1
  let step (n : ℕ) (prev : ℕ × PSL(2, ℝ)) :=
    exists_index_len_exceeds hγ (n + 1) (prev.1 + 1) (prev.2⁻¹ • x (n + 1))
  let base := exists_index_len_exceeds hγ 0 0 (x 0)
  let state : ℕ → ℕ × PSL(2, ℝ) := Nat.rec (base.choose, γ base.choose) fun n prev ↦
    ((step n prev).choose, prev.2 * γ (step n prev).choose)
  let p : ℕ → ℕ := fun n ↦ (state n).1
  have hp_mono : StrictMono p :=
    strictMono_nat_of_lt_succ fun n ↦ Nat.lt_of_succ_le (step n (state n)).choose_spec.1
  have hp_len : ∀ n : ℕ, translationLength (hγ.hyperbolic (p n)) ≤ 1 / (2 : ℝ) ^ (2 * n + 3) :=
    fun n ↦ n.casesOn base.choose_spec.2.1 fun m ↦ (step m (state m)).choose_spec.2.1
  have hbeta : ∀ n : ℕ, (state n).2 = betaProd (γ ∘ p) n := fun n ↦ by
    induction n with
    | zero => dsimp only [state, p]; rw [betaProd_zero]; rfl
    | succ n ih => dsimp only [state, p] at ih ⊢; rw [betaProd_succ, ← ih]; rfl
  let hα : IsNestedSequence (γ ∘ p) := hγ.subseq hp_mono
  obtain ⟨i, hi_eq⟩ := hf ⟨(vAlphaReal hα : OnePoint ℝ), ⟨⟨p, hp_mono, hp_len⟩, rfl⟩⟩
  have hi : x i = (vAlphaReal hα : OnePoint ℝ) := congrArg Subtype.val hi_eq
  have hsep := inv_betaProd_smul_vAlphaReal_gt_attractingReal hα
  cases i with
  | zero => exact absurd (base.choose_spec.2.2 (vAlphaReal hα) hi) (not_lt_of_gt hsep.1)
  | succ n =>
    obtain ⟨y, hy_gt, hy_eq⟩ := hsep.2 n
    exact absurd ((step n (state n)).choose_spec.2.2 y (by rw [hbeta n, hi]; exact hy_eq))
      (not_lt_of_gt hy_gt)

/-! ### 4. Horocyclic Partition and Nested-Sequence Main Theorem -/

/-- The descended horocyclic flow fixes every point at time `0`. -/
@[simp]
theorem surfHorocycleFlow_zero (Γ : Subgroup PSL(2, ℝ)) (u : UnitTangentSurface Γ) :
    surfHorocycleFlow Γ 0 u = u := by
  induction u using Quotient.inductionOn with | h v =>
  change surfHorocycleFlow Γ 0 (surfProj Γ v) = surfProj Γ v
  rw [surfHorocycleFlow_surfProj, horocycleFlow_zero]

/-- Group law for the descended horocyclic flow on $T^1 S$. -/
theorem surfHorocycleFlow_add (Γ : Subgroup PSL(2, ℝ)) (s₁ s₂ : ℝ) (u : UnitTangentSurface Γ) :
    surfHorocycleFlow Γ (s₁ + s₂) u = surfHorocycleFlow Γ s₁ (surfHorocycleFlow Γ s₂ u) := by
  induction u using Quotient.inductionOn with | h v =>
  change surfHorocycleFlow Γ (s₁ + s₂) (surfProj Γ v) =
    surfHorocycleFlow Γ s₁ (surfHorocycleFlow Γ s₂ (surfProj Γ v))
  simp only [surfHorocycleFlow_surfProj, horocycleFlow_add]

/-- Equivalence relation on $T^1 S$ partitioning it into horocyclic orbits $h_{\mathbb{R}}(u)$. -/
@[expose] def horocycleOrbitRel (Γ : Subgroup PSL(2, ℝ)) : Setoid (UnitTangentSurface Γ) where
  r v w := w ∈ horocycleOrbit Γ v
  iseqv :=
    ⟨mem_horocycleOrbit_self Γ,
      fun ⟨s, hs⟩ ↦ ⟨-s, by dsimp only at hs ⊢; rw [← hs, ← surfHorocycleFlow_add,
        neg_add_cancel, surfHorocycleFlow_zero]⟩,
      fun ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ ↦ ⟨s₂ + s₁, by
        dsimp only at hs₁ hs₂ ⊢; rw [surfHorocycleFlow_add, hs₁, hs₂]⟩⟩

/-- Two points on the same horocyclic orbit have identical horocyclic orbits. -/
theorem horocycleOrbit_eq_of_mem {Γ : Subgroup PSL(2, ℝ)} {v w : UnitTangentSurface Γ}
    (h : w ∈ horocycleOrbit Γ v) : horocycleOrbit Γ w = horocycleOrbit Γ v := by
  obtain ⟨s, rfl⟩ := h; ext z; constructor
  · rintro ⟨t, rfl⟩; exact ⟨t + s, by dsimp only; exact surfHorocycleFlow_add Γ t s v⟩
  · rintro ⟨t, rfl⟩; exact ⟨t - s, by dsimp only; rw [← surfHorocycleFlow_add, sub_add_cancel]⟩

/-- If $w \in W^{ss}(u)$, then its entire horocyclic orbit $h_{\mathbb{R}}(w)$ lies in
$W^{ss}(u)$. -/
theorem horocycleOrbit_subset_strongStableSet_of_mem {Γ : Subgroup PSL(2, ℝ)}
    {u w : UnitTangentSurface Γ} (hw : w ∈ strongStableSet Γ u) :
    horocycleOrbit Γ w ⊆ strongStableSet Γ u := by
  intro z hz; have hz' := horocycleOrbit_subset_strongStableSet Γ w hz
  rw [mem_strongStableSet_iff] at hw hz' ⊢
  refine squeeze_zero (fun t ↦ surfDistOne_nonneg Γ _ _)
    (fun t ↦ surfDistOne_triangle Γ _ (surfGeodesicFlow Γ t w) _) (by simpa using hw.add hz')

private theorem countable_forwardEndpoint_horocycleOrbit (Γ : Subgroup PSL(2, ℝ))
    [DiscreteTopology Γ] (v : UnitTangentSurface Γ) :
    ({ξ : OnePoint ℝ | ∃ w' : PSL(2, ℝ),
      surfProj Γ w' ∈ horocycleOrbit Γ v ∧ forwardEndpoint w' = ξ}).Countable := by
  have : Countable Γ := countable_of_discrete_psl Γ
  obtain ⟨v', rfl⟩ := Quotient.exists_rep v
  refine (Set.countable_range fun g : Γ ↦ (g : PSL(2, ℝ)) • forwardEndpoint v').mono ?_
  rintro ξ ⟨w', ⟨s, hs⟩, rfl⟩
  change surfHorocycleFlow Γ s (surfProj Γ v') = surfProj Γ w' at hs
  rw [surfHorocycleFlow_surfProj] at hs
  obtain ⟨g, hg⟩ := Quotient.exact hs
  change (g : PSL(2, ℝ)) * w' = horocycleFlow s v' at hg
  refine ⟨g⁻¹, ?_⟩
  rw [show w' = ((g⁻¹ : Γ) : PSL(2, ℝ)) * horocycleFlow s v' by rw [← hg]; simp [← mul_assoc],
    forwardEndpoint_mul, forwardEndpoint_horocycleFlow]

/-- Main Theorem for a nested sequence $(\gamma_n)_{n \ge 0}$ in a discrete subgroup $\Gamma$ at
the reference vector $u_0 = \pi(\tilde u_0)$. -/
theorem main_theorem_of_isNestedSequence (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    {γ : ℕ → PSL(2, ℝ)} (hγ : IsNestedSequence γ) (hsub : ∀ n : ℕ, γ n ∈ Γ) :
    let u₀ := surfProj Γ tildeU0
    horocycleOrbit Γ u₀ ⊂ strongStableSet Γ u₀ ∧
      ∃ S : Set (UnitTangentSurface Γ),
        S ⊆ strongStableSet Γ u₀ ∧
        (⋃ v ∈ S, horocycleOrbit Γ v) = strongStableSet Γ u₀ ∧
        S.PairwiseDisjoint (horocycleOrbit Γ) ∧ ¬ S.Countable := by
  intro u₀
  let S : Set (UnitTangentSurface Γ) :=
    Set.range fun q : Quotient.mk (horocycleOrbitRel Γ) '' strongStableSet Γ u₀ ↦ Quotient.out q.1
  have hS_sub : S ⊆ strongStableSet Γ u₀ := by
    rintro _ ⟨⟨q, w, hw, hqw⟩, rfl⟩
    exact horocycleOrbit_subset_strongStableSet_of_mem hw
      (Quotient.eq.mp (hqw.trans (Quotient.out_eq q).symm))
  have hS_union : (⋃ v ∈ S, horocycleOrbit Γ v) = strongStableSet Γ u₀ := by
    refine Set.Subset.antisymm (Set.iUnion₂_subset fun v hv ↦
      horocycleOrbit_subset_strongStableSet_of_mem (hS_sub hv)) fun w hw ↦ ?_
    let q : Quotient.mk (horocycleOrbitRel Γ) '' strongStableSet Γ u₀ := ⟨_, w, hw, rfl⟩
    exact Set.mem_iUnion₂.mpr ⟨Quotient.out q.1, ⟨q, rfl⟩, Quotient.eq.mp (Quotient.out_eq q.1)⟩
  have hS_disj : S.PairwiseDisjoint (horocycleOrbit Γ) := by
    rintro _ ⟨⟨q₁, _⟩, rfl⟩ _ ⟨⟨q₂, _⟩, rfl⟩ hne
    dsimp only [Function.onFun]; rw [Set.disjoint_left]; intro z hz₁ hz₂
    have hq : q₁ = q₂ := by
      rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
      exact (Quotient.eq.mpr hz₁).trans (Quotient.eq.mpr hz₂).symm
    exact hne (congrArg Quotient.out hq)
  have hS_uncount : ¬ S.Countable := fun hSc ↦ uncountable_wAlpha_forwardEndpoint hγ
    ((hSc.biUnion fun v _ ↦ countable_forwardEndpoint_horocycleOrbit Γ v).mono <| by
      rintro ξ ⟨p, rfl⟩; let hα := hγ.subseq p.2.1
      have hmem : surfProj Γ (wAlpha hα) ∈ ⋃ v ∈ S, horocycleOrbit Γ v := by
        rw [hS_union]; exact wAlpha_mem_strongStableSet Γ hα (fun n ↦ hsub (p.1 n)) p.2.2
      obtain ⟨v, hvS, hv_orb⟩ := Set.mem_iUnion₂.mp hmem
      exact Set.mem_iUnion₂.mpr ⟨v, hvS, wAlpha hα, hv_orb, forwardEndpoint_wAlpha hα⟩)
  refine ⟨ssubset_iff_subset_ne.mpr ⟨horocycleOrbit_subset_strongStableSet Γ u₀, fun heq ↦
    hS_uncount ((Set.countable_singleton (Quotient.mk (horocycleOrbitRel Γ) u₀).out).mono <| by
      rintro _ ⟨⟨q, w, hw, rfl⟩, rfl⟩
      exact congrArg Quotient.out
        (Quotient.sound (show horocycleOrbitRel Γ u₀ w from heq.symm.subset hw)).symm)⟩,
    S, hS_sub, hS_union, hS_disj, hS_uncount⟩

/-! ### 5. Conjugation Equivalence and Full Main Theorem -/

private theorem mem_conj_subgroup_iff (Γ : Subgroup PSL(2, ℝ)) (f g : PSL(2, ℝ)) :
    g ∈ Subgroup.map (MulAut.conj f : _ →* _) Γ ↔ f⁻¹ * g * f ∈ Γ := by
  simp only [Subgroup.mem_map, MonoidHom.coe_ofClass, MulAut.conj_apply]
  exact ⟨by rintro ⟨x, hx, rfl⟩; simpa [mul_assoc] using hx, fun h ↦ ⟨f⁻¹ * g * f, h, by group⟩⟩

/-- Equivalence $T^1(\Gamma \backslash \mathbb{H}^2) \simeq
T^1((f\Gamma f^{-1}) \backslash \mathbb{H}^2)$ induced by left multiplication by $f$. -/
@[expose] def conjUnitTangentEquiv (Γ : Subgroup PSL(2, ℝ)) (f : PSL(2, ℝ)) :
    UnitTangentSurface Γ ≃ UnitTangentSurface (Subgroup.map (MulAut.conj f : _ →* _) Γ) where
  toFun := Quotient.lift (fun v ↦ surfProj _ (f * v)) fun v₁ v₂ ⟨γ, hγ⟩ ↦ by
    have hγ' : (γ : PSL(2, ℝ)) * v₂ = v₁ := hγ
    rw [show f * v₁ = (f * (γ : PSL(2, ℝ)) * f⁻¹) * (f * v₂) by rw [← hγ']; group]
    exact surfProj_smul (Subgroup.map (MulAut.conj f : _ →* _) Γ)
      ⟨_, ⟨(γ : PSL(2, ℝ)), γ.2, rfl⟩⟩ (f * v₂)
  invFun := Quotient.lift (fun w ↦ surfProj Γ (f⁻¹ * w)) fun w₁ w₂ ⟨γ', hγ'⟩ ↦ by
    have hγ'' : (γ' : PSL(2, ℝ)) * w₂ = w₁ := hγ'
    rw [show f⁻¹ * w₁ = (f⁻¹ * (γ' : PSL(2, ℝ)) * f) * (f⁻¹ * w₂) by rw [← hγ'']; group]
    exact surfProj_smul Γ ⟨_, (mem_conj_subgroup_iff Γ f _).mp γ'.2⟩ (f⁻¹ * w₂)
  left_inv u := by
    induction u using Quotient.inductionOn with | h v =>
    change surfProj Γ (f⁻¹ * (f * v)) = surfProj Γ v; rw [← mul_assoc, inv_mul_cancel, one_mul]
  right_inv u' := by
    induction u' using Quotient.inductionOn with | h w =>
    change surfProj _ (f * (f⁻¹ * w)) = surfProj _ w; rw [← mul_assoc, mul_inv_cancel, one_mul]

/-- Action of `conjUnitTangentEquiv` on quotient projections. -/
@[simp] theorem conjUnitTangentEquiv_surfProj (Γ : Subgroup PSL(2, ℝ)) (f v : PSL(2, ℝ)) :
    conjUnitTangentEquiv Γ f (surfProj Γ v) =
      surfProj (Subgroup.map (MulAut.conj f : _ →* _) Γ) (f * v) := rfl

/-- Action of `(conjUnitTangentEquiv Γ f).symm` on quotient projections. -/
@[simp] theorem conjUnitTangentEquiv_symm_surfProj (Γ : Subgroup PSL(2, ℝ)) (f w : PSL(2, ℝ)) :
    (conjUnitTangentEquiv Γ f).symm
        (surfProj (Subgroup.map (MulAut.conj f : _ →* _) Γ) w) = surfProj Γ (f⁻¹ * w) := rfl

/-- `conjUnitTangentEquiv` intertwines the geodesic flow on the quotient bundles. -/
theorem conjUnitTangentEquiv_surfGeodesicFlow (Γ : Subgroup PSL(2, ℝ)) (f : PSL(2, ℝ))
    (t : ℝ) (u : UnitTangentSurface Γ) :
    conjUnitTangentEquiv Γ f (surfGeodesicFlow Γ t u) =
      surfGeodesicFlow (Subgroup.map (MulAut.conj f : _ →* _) Γ) t
        (conjUnitTangentEquiv Γ f u) := by
  induction u using Quotient.inductionOn with | h v =>
  change conjUnitTangentEquiv Γ f (surfGeodesicFlow Γ t (surfProj Γ v)) =
    surfGeodesicFlow _ t (conjUnitTangentEquiv Γ f (surfProj Γ v))
  simp only [surfGeodesicFlow_surfProj, conjUnitTangentEquiv_surfProj, mul_geodesicFlow]

/-- `conjUnitTangentEquiv` intertwines the horocyclic flow on the quotient bundles. -/
theorem conjUnitTangentEquiv_surfHorocycleFlow (Γ : Subgroup PSL(2, ℝ)) (f : PSL(2, ℝ))
    (s : ℝ) (u : UnitTangentSurface Γ) :
    conjUnitTangentEquiv Γ f (surfHorocycleFlow Γ s u) =
      surfHorocycleFlow (Subgroup.map (MulAut.conj f : _ →* _) Γ) s
        (conjUnitTangentEquiv Γ f u) := by
  induction u using Quotient.inductionOn with | h v =>
  change conjUnitTangentEquiv Γ f (surfHorocycleFlow Γ s (surfProj Γ v)) =
    surfHorocycleFlow _ s (conjUnitTangentEquiv Γ f (surfProj Γ v))
  simp only [surfHorocycleFlow_surfProj, conjUnitTangentEquiv_surfProj, mul_horocycleFlow]

/-- `conjUnitTangentEquiv` maps horocyclic orbits to horocyclic orbits. -/
theorem conjUnitTangentEquiv_image_horocycleOrbit (Γ : Subgroup PSL(2, ℝ)) (f : PSL(2, ℝ))
    (u : UnitTangentSurface Γ) :
    conjUnitTangentEquiv Γ f '' horocycleOrbit Γ u =
      horocycleOrbit (Subgroup.map (MulAut.conj f : _ →* _) Γ)
        (conjUnitTangentEquiv Γ f u) := by
  ext w; constructor
  · rintro ⟨_, ⟨s, rfl⟩, rfl⟩; exact ⟨s, (conjUnitTangentEquiv_surfHorocycleFlow Γ f s u).symm⟩
  · rintro ⟨s, rfl⟩
    exact ⟨surfHorocycleFlow Γ s u, ⟨s, rfl⟩, conjUnitTangentEquiv_surfHorocycleFlow Γ f s u⟩

/-- `conjUnitTangentEquiv` is an isometry for the quotient Ballmann metric `surfDistOne`. -/
theorem conjUnitTangentEquiv_surfDistOne (Γ : Subgroup PSL(2, ℝ)) (f : PSL(2, ℝ))
    (u v : UnitTangentSurface Γ) :
    surfDistOne (Subgroup.map (MulAut.conj f : _ →* _) Γ)
        (conjUnitTangentEquiv Γ f u) (conjUnitTangentEquiv Γ f v) = surfDistOne Γ u v := by
  induction u using Quotient.inductionOn with | h u' =>
  induction v using Quotient.inductionOn with | h v' =>
  change surfDistOne _ (conjUnitTangentEquiv Γ f (surfProj Γ u'))
      (conjUnitTangentEquiv Γ f (surfProj Γ v')) = surfDistOne Γ (surfProj Γ u') (surfProj Γ v')
  simp only [conjUnitTangentEquiv_surfProj, surfDistOne_surfProj]
  let Γ' := Subgroup.map (MulAut.conj f : PSL(2, ℝ) →* PSL(2, ℝ)) Γ
  let φ : Γ ≃ Γ' :=
    { toFun := fun γ ↦ ⟨f * (γ : PSL(2, ℝ)) * f⁻¹, ⟨(γ : PSL(2, ℝ)), γ.2, rfl⟩⟩
      invFun := fun γ' ↦ ⟨f⁻¹ * (γ' : PSL(2, ℝ)) * f, (mem_conj_subgroup_iff Γ f _).mp γ'.2⟩
      left_inv := fun _ ↦ Subtype.ext (by simp [mul_assoc])
      right_inv := fun _ ↦ Subtype.ext (by simp [mul_assoc]) }
  rw [← φ.iInf_comp]; congr 1; ext γ
  rw [show ((φ γ : Γ') : PSL(2, ℝ)) * (f * v') = f * ((γ : PSL(2, ℝ)) * v') by
    change (f * (γ : PSL(2, ℝ)) * f⁻¹) * (f * v') = f * ((γ : PSL(2, ℝ)) * v'); group,
    distOne_mul_left]

/-- `conjUnitTangentEquiv` maps strong-stable sets to strong-stable sets. -/
theorem conjUnitTangentEquiv_image_strongStableSet (Γ : Subgroup PSL(2, ℝ)) (f : PSL(2, ℝ))
    (u : UnitTangentSurface Γ) :
    conjUnitTangentEquiv Γ f '' strongStableSet Γ u =
      strongStableSet (Subgroup.map (MulAut.conj f : _ →* _) Γ)
        (conjUnitTangentEquiv Γ f u) := by
  have hiff (w : UnitTangentSurface Γ) :
      w ∈ strongStableSet Γ u ↔
        conjUnitTangentEquiv Γ f w ∈ strongStableSet (Subgroup.map (MulAut.conj f : _ →* _) Γ)
          (conjUnitTangentEquiv Γ f u) := by
    simp only [mem_strongStableSet_iff, ← conjUnitTangentEquiv_surfGeodesicFlow,
      conjUnitTangentEquiv_surfDistOne]
  ext w'; refine ⟨by rintro ⟨w, hw, rfl⟩; exact (hiff w).mp hw, fun hw' ↦
    ⟨(conjUnitTangentEquiv Γ f).symm w', (hiff _).mpr
      (by rwa [(conjUnitTangentEquiv Γ f).apply_symm_apply w']),
      (conjUnitTangentEquiv Γ f).apply_symm_apply w'⟩⟩

/-- Conjugating a discrete subgroup of $\mathrm{PSL}(2, \mathbb{R})$ yields a discrete
subgroup. -/
theorem discreteTopology_conj_subgroup (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    (f : PSL(2, ℝ)) :
    DiscreteTopology (Subgroup.map (MulAut.conj f : PSL(2, ℝ) →* PSL(2, ℝ)) Γ) := by
  let Γ' := Subgroup.map (MulAut.conj f : PSL(2, ℝ) →* PSL(2, ℝ)) Γ
  let φ : Γ' → Γ := fun x ↦ ⟨f⁻¹ * (x : PSL(2, ℝ)) * f, (mem_conj_subgroup_iff Γ f _).mp x.2⟩
  have hφ : Function.Injective φ := fun _ _ h ↦
    Subtype.ext (mul_left_cancel (mul_right_cancel (congrArg Subtype.val h)))
  rw [discreteTopology_iff_isOpen_singleton]; intro x
  rw [← show φ ⁻¹' {φ x} = {x} by
    ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff, hφ.eq_iff]]
  exact (isOpen_discrete {φ x}).preimage
    (((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _)

private theorem symm_image_eq_of_image_eq {α β : Type*} (e : α ≃ β) {A : Set α} {B : Set β}
    (h : e '' A = B) : A = e.symm '' B := by
  ext x; refine ⟨fun hx ↦ ⟨e x, h ▸ ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩, ?_⟩
  rintro ⟨y, hy, rfl⟩; rw [← h] at hy; obtain ⟨z, hz, hzy⟩ := hy; rwa [← hzy, e.symm_apply_apply]

/-- If $u \in T^1 S$ has a geodesic ray crossing infinitely many distinct closed geodesics whose
lengths converge to $0$, then $h_{\mathbb{R}} u \subsetneq W^{ss}(u)$ and $W^{ss}(u)$ is an
uncountable disjoint union of horocyclic orbits. -/
theorem main_theorem (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ] (u : UnitTangentSurface Γ)
    (γ₀ : ℕ → Γ) (hγ₀ : ∀ n : ℕ, IsHyperbolic (γ₀ n : PSL(2, ℝ)))
    (hdistinct : Function.Injective fun n : ℕ ↦
      pointProj Γ '' Set.range (geodesicLine (hyperbolicAxis (hγ₀ n))))
    (hcross : ∀ n : ℕ, ∃ t ≥ 0,
      surfBasepoint Γ (surfGeodesicFlow Γ t u) ∈
        pointProj Γ '' Set.range (geodesicLine (hyperbolicAxis (hγ₀ n))))
    (htend : Tendsto (fun n : ℕ ↦ translationLength (hγ₀ n)) atTop (𝓝 0)) :
    horocycleOrbit Γ u ⊂ strongStableSet Γ u ∧
      ∃ S : Set (UnitTangentSurface Γ),
        S ⊆ strongStableSet Γ u ∧
        (⋃ v ∈ S, horocycleOrbit Γ v) = strongStableSet Γ u ∧
        S.PairwiseDisjoint (horocycleOrbit Γ) ∧ ¬ S.Countable := by
  obtain ⟨γ', f, hγ, hu⟩ :=
    exists_nestedSequence_of_crosses_closed_geodesics Γ u γ₀ hγ₀ hdistinct hcross htend
  let Γ' := Subgroup.map (MulAut.conj f : PSL(2, ℝ) →* PSL(2, ℝ)) Γ
  have : DiscreteTopology Γ' := discreteTopology_conj_subgroup Γ f
  obtain ⟨hssub', S', hS'_sub, hS'_union, hS'_disj, hS'_uncount⟩ :=
    main_theorem_of_isNestedSequence Γ' hγ
      (fun n ↦ show f * (γ' n : PSL(2, ℝ)) * f⁻¹ ∈ Γ' from ⟨(γ' n : PSL(2, ℝ)), (γ' n).2, rfl⟩)
  let e := conjUnitTangentEquiv Γ f
  have heu : e u = surfProj Γ' tildeU0 := by
    rw [← hu]; dsimp only [e]; rw [conjUnitTangentEquiv_surfProj, mul_inv_cancel_left]
  let S : Set (UnitTangentSurface Γ) := e.symm '' S'
  have hhor_symm (v' : UnitTangentSurface Γ') :
      horocycleOrbit Γ (e.symm v') = e.symm '' horocycleOrbit Γ' v' :=
    symm_image_eq_of_image_eq e
      (by rw [conjUnitTangentEquiv_image_horocycleOrbit, e.apply_symm_apply])
  have hW_symm : strongStableSet Γ u = e.symm '' strongStableSet Γ' (e u) :=
    symm_image_eq_of_image_eq e (conjUnitTangentEquiv_image_strongStableSet Γ f u)
  refine ⟨ssubset_iff_subset_ne.mpr ⟨horocycleOrbit_subset_strongStableSet Γ u, fun heq ↦
    hssub'.ne (by
      rw [← heu, ← conjUnitTangentEquiv_image_horocycleOrbit,
        ← conjUnitTangentEquiv_image_strongStableSet, heq])⟩,
    S, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨v', hv', rfl⟩; rw [hW_symm, heu]; exact ⟨v', hS'_sub hv', rfl⟩
  · refine Set.Subset.antisymm (Set.iUnion₂_subset fun v ⟨v', hv', hv_eq⟩ ↦ ?_) fun w hw ↦ ?_
    · rw [← hv_eq, hhor_symm v', hW_symm, heu, ← hS'_union]
      exact Set.image_mono fun _ hz ↦ Set.mem_iUnion₂.mpr ⟨v', hv', hz⟩
    · rw [hW_symm, heu] at hw; obtain ⟨w', hw', rfl⟩ := hw; rw [← hS'_union] at hw'
      obtain ⟨v', hv', hzw'⟩ := Set.mem_iUnion₂.mp hw'
      exact Set.mem_iUnion₂.mpr ⟨e.symm v', ⟨v', hv', rfl⟩, (hhor_symm v').symm ▸ ⟨w', hzw', rfl⟩⟩
  · rintro _ ⟨v₁', hv₁', rfl⟩ _ ⟨v₂', hv₂', rfl⟩ hne
    dsimp only [Function.onFun]; rw [hhor_symm v₁', hhor_symm v₂', Set.disjoint_left]
    rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hz⟩
    obtain rfl := e.symm.injective hz.symm
    exact Set.disjoint_left.mp (hS'_disj hv₁' hv₂' fun h ↦ hne (congrArg e.symm h)) hz₁ hz₂
  · intro hSc
    have hS' : S' = e '' S := by
      ext v'; exact ⟨fun hv' ↦ ⟨e.symm v', ⟨v', hv', rfl⟩, e.apply_symm_apply v'⟩,
        by rintro ⟨_, ⟨w', hw', rfl⟩, rfl⟩; rwa [e.apply_symm_apply]⟩
    exact hS'_uncount (hS' ▸ hSc.image e)

/-- Strong-stable-set dichotomy and uncountable horocycle decomposition stated for the
Sasaki-type metric $d_2$ and $W_{d_2}^{ss}(u)$. -/
theorem main_theorem_distTwo (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    (u : UnitTangentSurface Γ) (γ₀ : ℕ → Γ) (hγ₀ : ∀ n : ℕ, IsHyperbolic (γ₀ n : PSL(2, ℝ)))
    (hdistinct : Function.Injective fun n : ℕ ↦
      pointProj Γ '' Set.range (geodesicLine (hyperbolicAxis (hγ₀ n))))
    (hcross : ∀ n : ℕ, ∃ t ≥ 0,
      surfBasepoint Γ (surfGeodesicFlow Γ t u) ∈
        pointProj Γ '' Set.range (geodesicLine (hyperbolicAxis (hγ₀ n))))
    (htend : Tendsto (fun n : ℕ ↦ translationLength (hγ₀ n)) atTop (𝓝 0)) :
    horocycleOrbit Γ u ⊂ strongStableSetTwo Γ u ∧
      ∃ S : Set (UnitTangentSurface Γ),
        S ⊆ strongStableSetTwo Γ u ∧
        (⋃ v ∈ S, horocycleOrbit Γ v) = strongStableSetTwo Γ u ∧
        S.PairwiseDisjoint (horocycleOrbit Γ) ∧ ¬ S.Countable := by
  rw [← strongStableSet_eq_strongStableSetTwo Γ u]
  exact main_theorem Γ u γ₀ hγ₀ hdistinct hcross htend

/-- Concrete non-vacuity instantiation of `main_theorem` and `main_theorem_distTwo` on the
Schottky subgroup $\Gamma = \langle \gamma_n : n \ge 0 \rangle$ and reference vector
$u_0 = \pi(\tilde u_0)$. -/
theorem main_theorem_schottky_witness :
    let Γ := Subgroup.closure (Set.range schottkyGen)
    let u := surfProj Γ tildeU0
    (horocycleOrbit Γ u ⊂ strongStableSet Γ u ∧
      ∃ S : Set (UnitTangentSurface Γ),
        S ⊆ strongStableSet Γ u ∧
        (⋃ v ∈ S, horocycleOrbit Γ v) = strongStableSet Γ u ∧
        S.PairwiseDisjoint (horocycleOrbit Γ) ∧ ¬ S.Countable) ∧
    (horocycleOrbit Γ u ⊂ strongStableSetTwo Γ u ∧
      ∃ S : Set (UnitTangentSurface Γ),
        S ⊆ strongStableSetTwo Γ u ∧
        (⋃ v ∈ S, horocycleOrbit Γ v) = strongStableSetTwo Γ u ∧
        S.PairwiseDisjoint (horocycleOrbit Γ) ∧ ¬ S.Countable) := by
  let Γ := Subgroup.closure (Set.range schottkyGen)
  have : DiscreteTopology Γ := discreteTopology_closure_schottkyGen
  let γ₀ : ℕ → Γ := fun n ↦ ⟨schottkyGen n, Subgroup.subset_closure ⟨n, rfl⟩⟩
  have hdistinct : Function.Injective fun n : ℕ ↦
      pointProj Γ '' Set.range (geodesicLine (hyperbolicAxis (isHyperbolic_schottkyGen n))) := by
    simp_rw [pointProj_def]; exact injective_quotient_axis_schottkyGen
  have hcross : ∀ n : ℕ, ∃ t ≥ 0,
      surfBasepoint Γ (surfGeodesicFlow Γ t (surfProj Γ tildeU0)) ∈
        pointProj Γ '' Set.range (geodesicLine (hyperbolicAxis (isHyperbolic_schottkyGen n))) :=
    fun n ↦ ⟨Real.log (schottkyCenter n), (log_schottkyCenter_pos n).le,
      geodesicLine tildeU0 (Real.log (schottkyCenter n)), crossing_schottkyGen n,
      (surfBasepoint_surfGeodesicFlow Γ (Real.log (schottkyCenter n)) tildeU0).symm⟩
  exact ⟨main_theorem Γ (surfProj Γ tildeU0) γ₀ isHyperbolic_schottkyGen hdistinct hcross
      (tendsto_schottkyLen.congr fun n ↦ (translationLength_schottkyGen n).symm),
    main_theorem_distTwo Γ (surfProj Γ tildeU0) γ₀ isHyperbolic_schottkyGen hdistinct hcross
      (tendsto_schottkyLen.congr fun n ↦ (translationLength_schottkyGen n).symm)⟩

end Papers.arxiv_2604_02649
