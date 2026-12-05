module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aastha Kataria, Devansh Desai, Ashwini
   Dalvi, Sagar Korde, Abhijeet Pasi, Irfan N A Siddavatam, Sudhir Ranjan Jain, "A Quantum
   Algorithm for Random Number Generation", arXiv:2606.13034, https://arxiv.org/abs/2606.13034.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_13034.GroupWalk
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.Perm
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Aldous--Diaconis Strong Uniform Time Bound for the Top-to-Random Shuffle

This module formalizes the strong uniform time bound and expected stopping time of Theorem 1
(`thm:aldous`, `eq:classical_bound`, `main.tex:304-321`) of Kataria et al. (`arXiv:2606.13034`),
originally due to Aldous and Diaconis (1986), for the top-to-random card shuffle on
$S_n = \mathrm{Equiv.Perm}(\mathrm{Fin}\,n)$. The mixing-time upper bound
$t_{\mathrm{mix}}(e^{-c}) \le n \ln n + c n$ is proved in
`Papers.arxiv_2606_13034.AldousDiaconisMixing`.

## Main definitions

* `Papers.arxiv_2606_13034.topToRandomStep`: the permutation removing the top card at
  position `0` and reinserting it at position `j`.
* `Papers.arxiv_2606_13034.topToRandomPMF`: the uniform step distribution $T$ over the $n$
  top-to-random insertions on $S_n$.
* `Papers.arxiv_2606_13034.topToRandomChain`: the top-to-random shuffle as a
  `Cslib.Probability.MarkovChain` on $S_n$.
* `Papers.arxiv_2606_13034.stageChain`: the marginal Markov chain on `{0, ..., n}` tracking
  the number of cards below the original bottom card (with absorbing state `n` for $\tau \le k$).
* `Papers.arxiv_2606_13034.strongUniformTail`: $\mathbb{P}(\tau > k)$.
* `Papers.arxiv_2606_13034.expectedStrongUniformTime`: $\mathbb{E}[\tau] = \sum_{k=0}^\infty
  \mathbb{P}(\tau > k)$.

## Main results

* `Papers.arxiv_2606_13034.aldous_diaconis_tv_le_tail`:
  $\|T^{*k} - U\|_{\mathrm{TV}} \le \mathbb{P}(\tau > k)$ for all $n \ge 1$ and $k \ge 0$.
* `Papers.arxiv_2606_13034.aldous_diaconis_expected_time`:
  $\mathbb{E}[\tau] = n \cdot H_n$ (`eq:classical_bound`, `main.tex:314`).
* `Papers.arxiv_2606_13034.aldous_diaconis_expected_time_asymp`:
  $\mathbb{E}[\tau] / (n \ln n) \to 1$ as $n \to \infty$.
-/

public section

open scoped ENNReal Cslib.Probability.PMF Topology

namespace Papers.arxiv_2606_13034

open Cslib.Probability Cslib.Probability.PMF Filter

/-- One top-to-random insertion at position `j`: the deck `(π * topToRandomStep n j)` removes
the top card `π 0`, shifts cards at positions `1..j` up to `0..j-1`, places `π 0` at `j`, and
leaves positions `> j` fixed (`main.tex:205-207`, `main.tex:241-243`). -/
def topToRandomStep (n : ℕ) [NeZero n] (j : Fin n) : Equiv.Perm (Fin n) where
  toFun i :=
    if h : i.1 < j.1 then ⟨i.1 + 1, by omega⟩
    else if i = j then ⟨0, NeZero.pos n⟩
    else i
  invFun k :=
    if k.1 = 0 then j
    else if k.1 ≤ j.1 then ⟨k.1 - 1, by omega⟩
    else k
  left_inv i := by
    ext
    by_cases h1 : i.1 < j.1
    · simp [h1]
    · by_cases h2 : i = j
      · subst h2; simp
      · have h3 : j.1 < i.1 := by omega
        have h4 : i.1 ≠ 0 := by omega
        have h5 : ¬ i.1 ≤ j.1 := by omega
        simp [h1, h2, h4, h5]
  right_inv k := by
    ext
    by_cases h0 : k.1 = 0
    · have hk : k = ⟨0, NeZero.pos n⟩ := Fin.ext h0
      subst hk; simp
    · by_cases h1 : k.1 ≤ j.1
      · have hlt : k.1 - 1 < j.1 := by omega
        simp [h0, h1, hlt]; omega
      · have h2 : ¬ k.1 < j.1 := by omega
        have h3 : k ≠ j := fun heq => h1 (by simp [heq])
        simp [h0, h1, h2, h3]

/-- The top-to-random shuffle probability distribution `T` on `S_n` (`main.tex:208-211`). -/
noncomputable def topToRandomPMF (n : ℕ) [NeZero n] : PMF (Equiv.Perm (Fin n)) :=
  (PMF.uniformOfFintype (Fin n)).map (topToRandomStep n)

/-- The top-to-random shuffle Markov chain on `S_n`. -/
noncomputable def topToRandomChain (n : ℕ) [NeZero n] : MarkovChain (Equiv.Perm (Fin n)) :=
  groupWalk (topToRandomPMF n)

/-- Stage update tracking how many cards lie strictly below the original bottom card (stage
`s < n` means `s` cards below it, so it sits at position `n - 1 - s`; stage `n` means it has
reached position `0` and been reinserted, i.e., `τ ≤ k`). -/
def stageStep (n : ℕ) (s : Fin (n + 1)) (j : Fin n) : Fin (n + 1) :=
  if h : s.1 < n then
    if n - 1 - s.1 ≤ j.1 then ⟨s.1 + 1, by omega⟩ else s
  else s

/-- Marginal Markov chain on stages `{0, ..., n}` for the strong uniform time `τ`. -/
noncomputable def stageChain (n : ℕ) [NeZero n] : MarkovChain (Fin (n + 1)) where
  step s := (PMF.uniformOfFintype (Fin n)).map (stageStep n s)

/-- Joint Markov chain coupling the deck permutation in `S_n` with the bottom-card stage. -/
noncomputable def jointTopToRandom (n : ℕ) [NeZero n] :
    MarkovChain (Equiv.Perm (Fin n) × Fin (n + 1)) where
  step p := (PMF.uniformOfFintype (Fin n)).map fun j =>
    (p.1 * topToRandomStep n j, stageStep n p.2 j)

/-- Tail probability `P(τ > k)` of the Aldous--Diaconis strong uniform time `τ`. -/
noncomputable def strongUniformTail (n : ℕ) [NeZero n] (k : ℕ) : ℝ :=
  1 - (((stageChain n ^ k) 0) (Fin.last n)).toReal

/-- Expected value `E[τ] = ∑' k, P(τ > k)` of the strong uniform time `τ`. -/
noncomputable def expectedStrongUniformTime (n : ℕ) [NeZero n] : ℝ :=
  ∑' k : ℕ, strongUniformTail n k

theorem topToRandomStep_apply_lt {n : ℕ} [NeZero n] (j i : Fin n) (h : i.1 < j.1) :
    (topToRandomStep n j i).1 = i.1 + 1 := by
  have hfin : i < j := h
  simp [topToRandomStep, hfin]

theorem topToRandomStep_apply_self {n : ℕ} [NeZero n] (j : Fin n) :
    topToRandomStep n j j = ⟨0, NeZero.pos n⟩ := by
  simp [topToRandomStep]

theorem topToRandomStep_apply_gt {n : ℕ} [NeZero n] (j i : Fin n) (h : j.1 < i.1) :
    topToRandomStep n j i = i := by
  have h1 : ¬ i < j := fun hlt => by omega
  have h2 : i ≠ j := fun heq => by omega
  simp [topToRandomStep, h1, h2]

theorem topToRandomStep_injective (n : ℕ) [NeZero n] :
    Function.Injective (topToRandomStep n) := by
  intro a b hab
  have h0 : topToRandomStep n a a = topToRandomStep n b a := by rw [hab]
  rw [topToRandomStep_apply_self] at h0
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hval := congrArg Fin.val h0
    rw [topToRandomStep_apply_lt b a hlt] at hval
    simp at hval
  · rw [topToRandomStep_apply_gt b a hgt] at h0
    have hval := congrArg Fin.val h0
    simp at hval
    omega

theorem topToRandomChain_eq_groupWalk (n : ℕ) [NeZero n] :
    topToRandomChain n = groupWalk (topToRandomPMF n) := by rfl

theorem strongUniformTail_eq_one_sub (n : ℕ) [NeZero n] (k : ℕ) :
    strongUniformTail n k = 1 - (((stageChain n ^ k) 0) (Fin.last n)).toReal := by rfl

theorem topToRandomPMF_apply_step (n : ℕ) [NeZero n] (j : Fin n) :
    topToRandomPMF n (topToRandomStep n j) = (n : ℝ≥0∞)⁻¹ := by
  rw [topToRandomPMF, PMF.map_apply, tsum_fintype, Finset.sum_eq_single j]
  · simp [PMF.uniformOfFintype_apply]
  · intro j' _ hne
    have : topToRandomStep n j ≠ topToRandomStep n j' :=
      fun h => hne (topToRandomStep_injective n h).symm
    simp [this]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

theorem topToRandomPMF_apply_of_not_mem (n : ℕ) [NeZero n] (π : Equiv.Perm (Fin n))
    (h : ∀ j : Fin n, topToRandomStep n j ≠ π) :
    topToRandomPMF n π = 0 := by
  rw [topToRandomPMF, PMF.map_apply, tsum_fintype]
  refine Finset.sum_eq_zero fun j _ => ?_
  simp [Ne.symm (h j)]

/-! ### Part 1: Strong Uniform Time Invariant and TV Upper Bound -/

private lemma topToRandomStep_symm_zero {n : ℕ} [NeZero n] (j : Fin n) :
    (topToRandomStep n j)⁻¹ ⟨0, NeZero.pos n⟩ = j := by
  change (topToRandomStep n j).invFun ⟨0, NeZero.pos n⟩ = j
  simp [topToRandomStep]

private lemma topToRandomStep_symm_le {n : ℕ} [NeZero n] (j k : Fin n)
    (h0 : 0 < k.1) (h1 : k.1 ≤ j.1) :
    ((topToRandomStep n j)⁻¹ k).1 = k.1 - 1 := by
  change ((topToRandomStep n j).invFun k).1 = k.1 - 1
  have hne : k ≠ 0 := fun h => by rw [h] at h0; simp at h0
  have hle : k ≤ j := h1
  simp [topToRandomStep, hne, hle]

private lemma topToRandomStep_symm_gt {n : ℕ} [NeZero n] (j k : Fin n) (h : j.1 < k.1) :
    (topToRandomStep n j)⁻¹ k = k := by
  change (topToRandomStep n j).invFun k = k
  have h0 : k ≠ 0 := fun hk => by rw [hk] at h; simp at h
  have h1 : ¬ k ≤ j := fun hle => by
    have : k.1 ≤ j.1 := hle
    omega
  simp [topToRandomStep, h0, h1]

private lemma conj_topToRandomStep_fixes {n : ℕ} [NeZero n] {s : ℕ} (hs : s < n)
    {σ : Equiv.Perm (Fin n)} (hσ : ∀ i : Fin n, i.1 < n - (s + 1) → σ i = i)
    {j : Fin n} (hj : n - (s + 1) ≤ j.1) :
    ∀ i : Fin n, i.1 < n - s →
      (topToRandomStep n (σ j) * σ * (topToRandomStep n j)⁻¹) i = i := by
  have hσj : n - (s + 1) ≤ (σ j).1 := by
    by_contra hlt
    push Not at hlt
    have hjj : σ j = j := σ.injective (hσ (σ j) hlt)
    omega
  intro i hi
  simp only [Equiv.Perm.mul_apply]
  by_cases hi0 : i.1 = 0
  · have hi_eq : i = ⟨0, NeZero.pos n⟩ := Fin.ext hi0
    subst hi_eq
    rw [topToRandomStep_symm_zero, topToRandomStep_apply_self]
  · have hi_pos : 0 < i.1 := by omega
    have hi_le_j : i.1 ≤ j.1 := by omega
    have hpre : ((topToRandomStep n j)⁻¹ i).1 = i.1 - 1 :=
      topToRandomStep_symm_le j i hi_pos hi_le_j
    have hpre_lt : ((topToRandomStep n j)⁻¹ i).1 < n - (s + 1) := by omega
    rw [hσ _ hpre_lt]
    have hlt_σj : ((topToRandomStep n j)⁻¹ i).1 < (σ j).1 := by omega
    ext
    rw [topToRandomStep_apply_lt _ _ hlt_σj, hpre]
    omega

private lemma commute_topToRandomStep_symm {n : ℕ} [NeZero n] {s : ℕ}
    {σ : Equiv.Perm (Fin n)} (hσ : ∀ i : Fin n, i.1 < n - s → σ i = i)
    {j : Fin n} (hj : j.1 < n - 1 - s) :
    σ * (topToRandomStep n j)⁻¹ = (topToRandomStep n j)⁻¹ * σ := by
  ext i
  simp only [Equiv.Perm.mul_apply]
  by_cases hi : i.1 < n - s
  · rw [hσ i hi]
    have hpre_lt : ((topToRandomStep n j)⁻¹ i).1 < n - s := by
      by_cases h0 : i.1 = 0
      · have hi0 : i = ⟨0, NeZero.pos n⟩ := Fin.ext h0
        subst hi0; rw [topToRandomStep_symm_zero]; omega
      · by_cases hle : i.1 ≤ j.1
        · rw [topToRandomStep_symm_le j i (by omega) hle]; omega
        · rw [topToRandomStep_symm_gt j i (by omega)]; exact hi
    rw [hσ _ hpre_lt]
  · have hσi_ge : n - s ≤ (σ i).1 := by
      by_contra hlt
      push Not at hlt
      have heq : σ i = i := σ.injective (hσ (σ i) hlt)
      omega
    have hj_lt_i : j.1 < i.1 := by omega
    have hj_lt_σi : j.1 < (σ i).1 := by omega
    rw [topToRandomStep_symm_gt j i hj_lt_i, topToRandomStep_symm_gt j (σ i) hj_lt_σi]

private lemma jointTopToRandom_map_fst {n : ℕ} [NeZero n] (k : ℕ) :
    ((jointTopToRandom n ^ k) (1, 0)).map Prod.fst = convPow (topToRandomPMF n) k := by
  rw [← groupWalk_pow_one]
  induction k with
  | zero =>
    simp [MarkovChain.one_apply]
  | succ k ih =>
    rw [MarkovChain.pow_succ_apply, MarkovChain.pow_succ_apply, PMF.map_bind, ← ih, PMF.bind_map]
    refine congrArg _ (funext fun p => ?_)
    dsimp only [Function.comp_def]
    rw [groupWalk_apply]
    simp [jointTopToRandom, topToRandomPMF, PMF.map_comp, Function.comp_def]

private lemma jointTopToRandom_map_snd {n : ℕ} [NeZero n] (k : ℕ) :
    ((jointTopToRandom n ^ k) (1, 0)).map Prod.snd = (stageChain n ^ k) 0 := by
  induction k with
  | zero =>
    simp [MarkovChain.one_apply]
  | succ k ih =>
    rw [MarkovChain.pow_succ_apply, MarkovChain.pow_succ_apply, PMF.map_bind, ← ih, PMF.bind_map]
    refine congrArg _ (funext fun p => ?_)
    simp [jointTopToRandom, stageChain, PMF.map_comp, Function.comp_def]

private def IsTailUniform (n : ℕ) (μ : PMF (Equiv.Perm (Fin n) × Fin (n + 1))) : Prop :=
  ∀ (s : Fin (n + 1)) (π σ : Equiv.Perm (Fin n)),
    (∀ i : Fin n, i.1 < n - s.1 → σ i = i) → μ (π * σ, s) = μ (π, s)

private lemma isTailUniform_jointTopToRandom {n : ℕ} [NeZero n] (k : ℕ) :
    IsTailUniform n ((jointTopToRandom n ^ k) (1, 0)) := by
  induction k with
  | zero =>
    intro s π σ hσ
    simp only [pow_zero, MarkovChain.one_apply, PMF.pure_apply]
    by_cases hs : s = 0
    · subst hs
      have hσ1 : σ = 1 := by
        ext i
        exact congrArg Fin.val (hσ i (by simp))
      rw [hσ1, mul_one]
    · have h1 : (π * σ, s) ≠ (1, 0) := fun h => hs (congrArg Prod.snd h)
      have h2 : (π, s) ≠ (1, 0) := fun h => hs (congrArg Prod.snd h)
      simp [h1, h2]
  | succ k ih =>
    intro s' π σ hσ
    set μ := (jointTopToRandom n ^ k) (1, 0)
    have hexpand : ∀ π' : Equiv.Perm (Fin n),
        ((jointTopToRandom n ^ (k + 1)) (1, 0)) (π', s') =
          (n : ℝ≥0∞)⁻¹ *
            ∑ j : Fin n, ∑ s : Fin (n + 1),
              if stageStep n s j = s' then μ (π' * (topToRandomStep n j)⁻¹, s) else 0 := by
      intro π'
      rw [MarkovChain.pow_succ_apply, PMF.bind_apply, tsum_fintype]
      simp only [jointTopToRandom, PMF.map_apply, PMF.uniformOfFintype_apply, Fintype.card_fin,
        tsum_fintype]
      rw [Finset.mul_sum]
      calc
        ∑ p : Equiv.Perm (Fin n) × Fin (n + 1),
            μ p * ∑ j : Fin n,
              (if (π', s') = (p.1 * topToRandomStep n j, stageStep n p.2 j)
                then (n : ℝ≥0∞)⁻¹ else 0)
            = ∑ p : Equiv.Perm (Fin n) × Fin (n + 1),
                (n : ℝ≥0∞)⁻¹ * ∑ j : Fin n,
                  if (π', s') = (p.1 * topToRandomStep n j, stageStep n p.2 j) then μ p else 0 := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases h : (π', s') = (p.1 * topToRandomStep n j, stageStep n p.2 j)
          · simp [h, mul_comm]
          · simp [h]
        _ = (n : ℝ≥0∞)⁻¹ * ∑ p : Equiv.Perm (Fin n) × Fin (n + 1), ∑ j : Fin n,
              if (π', s') = (p.1 * topToRandomStep n j, stageStep n p.2 j) then μ p else 0 := by
          rw [← Finset.mul_sum]
        _ = ∑ j : Fin n, (n : ℝ≥0∞)⁻¹ * ∑ s : Fin (n + 1),
              if stageStep n s j = s' then μ (π' * (topToRandomStep n j)⁻¹, s) else 0 := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          congr 1
          rw [Fintype.sum_prod_type_right]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_eq_single (π' * (topToRandomStep n j)⁻¹)]
          · by_cases hs : stageStep n s j = s'
            · simp [hs, mul_assoc]
            · rw [ite_eq_right hs, ite_eq_right (fun h => hs (congrArg Prod.snd h).symm)]
          · intro τ _ hne
            have hne' : (π', s') ≠ (τ * topToRandomStep n j, stageStep n s j) := by
              intro h
              apply hne
              have h1 : π' = τ * topToRandomStep n j := congrArg Prod.fst h
              rw [h1, mul_inv_cancel_right]
            rw [ite_eq_right hne']
          · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    rw [hexpand (π * σ), hexpand π]
    congr 1
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hsame : s = s'
    · subst hsame
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hstep
      · by_cases hsn : s.1 < n
        · have hjlt : j.1 < n - 1 - s.1 := by
            by_contra hge
            push Not at hge
            have : (stageStep n s j).1 = s.1 + 1 := by simp [stageStep, hsn, hge]
            rw [hstep] at this
            omega
          rw [mul_assoc, commute_topToRandomStep_symm hσ hjlt, ← mul_assoc]
          exact ih s (π * (topToRandomStep n j)⁻¹) σ hσ
        · have hsn_eq : s.1 = n := by omega
          have htriv : ∀ i : Fin n, i.1 < n - s.1 →
              ((topToRandomStep n j) * σ * (topToRandomStep n j)⁻¹) i = i := by
            intro i hi; omega
          have hmul : π * σ * (topToRandomStep n j)⁻¹ =
              (π * (topToRandomStep n j)⁻¹) *
                ((topToRandomStep n j) * σ * (topToRandomStep n j)⁻¹) := by
            group
          rw [hmul]
          exact ih s (π * (topToRandomStep n j)⁻¹) _ htriv
      · rfl
    · by_cases hpred : s.1 + 1 = s'.1
      · have hsn : s.1 < n := by omega
        have hcond : ∀ j : Fin n, stageStep n s j = s' ↔ n - 1 - s.1 ≤ j.1 := by
          intro j
          constructor
          · intro h
            by_contra hlt
            push Not at hlt
            have hnotle : ¬ n - 1 - s.1 ≤ j.1 := by omega
            have : stageStep n s j = s := by simp [stageStep, hsn, hnotle]
            exact hsame (this.symm.trans h)
          · intro hge
            ext
            simp [stageStep, hsn, hge, hpred]
        simp_rw [hcond]
        refine Fintype.sum_equiv σ _ _ fun j => ?_
        have hiff : n - 1 - s.1 ≤ j.1 ↔ n - 1 - s.1 ≤ (σ j).1 := by
          have hsub : n - 1 - s.1 = n - s'.1 := by omega
          rw [hsub]
          constructor
          · intro hj
            by_contra hlt
            push Not at hlt
            have heq : σ j = j := σ.injective (hσ (σ j) hlt)
            omega
          · intro hσj
            by_contra hlt
            push Not at hlt
            rw [hσ j hlt] at hσj
            omega
        by_cases hj : n - 1 - s.1 ≤ j.1
        · have hσj : n - 1 - s.1 ≤ (σ j).1 := hiff.mp hj
          simp only [hj, hσj, ↓reduceIte]
          have hσ' : ∀ i : Fin n, i.1 < n - (s.1 + 1) → σ i = i := by
            intro i hi; exact hσ i (by omega)
          have hfix := conj_topToRandomStep_fixes hsn hσ' (by omega : n - (s.1 + 1) ≤ j.1)
          have hmul : π * σ * (topToRandomStep n j)⁻¹ =
              (π * (topToRandomStep n (σ j))⁻¹) *
                (topToRandomStep n (σ j) * σ * (topToRandomStep n j)⁻¹) := by
            group
          rw [hmul]
          exact ih s (π * (topToRandomStep n (σ j))⁻¹) _ hfix
        · have hσj : ¬ n - 1 - s.1 ≤ (σ j).1 := fun h => hj (hiff.mpr h)
          simp [hj, hσj]
      · have hne : ∀ j : Fin n, stageStep n s j ≠ s' := by
          intro j h
          unfold stageStep at h
          split_ifs at h with h1 h2
          · exact hpred (congrArg Fin.val h)
          · exact hsame h
          · exact hsame h
        simp [hne]

/-- **Theorem 1 (Aldous--Diaconis, part 1; `thm:aldous`, `main.tex:310`)**:
For all $n \ge 1$ and $k \ge 0$, the total variation distance between $T^{*k}$ and the uniform
distribution $U$ on $S_n$ is bounded above by $\mathbb{P}(\tau > k)$. -/
theorem aldous_diaconis_tv_le_tail (n : ℕ) [NeZero n] (k : ℕ) :
    dist (convPow (topToRandomPMF n) k) (PMF.uniformOfFintype (Equiv.Perm (Fin n))) ≤
      strongUniformTail n k := by
  classical
  set μ := (jointTopToRandom n ^ k) (1, 0)
  have hconst : ∀ π : Equiv.Perm (Fin n), μ (π, Fin.last n) = μ (1, Fin.last n) := by
    intro π
    have h := isTailUniform_jointTopToRandom (n := n) k (Fin.last n) 1 π (fun i hi => by
      simp [Fin.last] at hi)
    simpa [one_mul] using h
  have hsum_last :
      ((Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞) * μ (1, Fin.last n)) =
        ((stageChain n ^ k) 0) (Fin.last n) := by
    rw [← jointTopToRandom_map_snd, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    calc
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞) * μ (1, Fin.last n)
          = ∑ _π : Equiv.Perm (Fin n), μ (1, Fin.last n) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ∑ π : Equiv.Perm (Fin n), ∑ s : Fin (n + 1),
            @ite ℝ≥0∞ (Fin.last n = s) (Classical.propDecidable _) (μ (π, s)) 0 := by
        refine Finset.sum_congr rfl fun π _ => ?_
        rw [Finset.sum_eq_single (Fin.last n)]
        · simp [hconst π]
        · intro s _ hne; simp [Ne.symm hne]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have hlast_eq : ∀ π : Equiv.Perm (Fin n),
      (μ (π, Fin.last n)).toReal =
        (1 - strongUniformTail n k) *
          ((PMF.uniformOfFintype (Equiv.Perm (Fin n))) π).toReal := by
    intro π
    rw [hconst π, strongUniformTail, sub_sub_cancel, PMF.uniformOfFintype_apply,
      ENNReal.toReal_inv, ENNReal.toReal_natCast]
    have hcard_pos : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin n)) := by
      exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin n))
    have hreal :
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * (μ (1, Fin.last n)).toReal =
          (((stageChain n ^ k) 0) (Fin.last n)).toReal := by
      rw [← hsum_last, ENNReal.toReal_mul, ENNReal.toReal_natCast]
    field_simp [hcard_pos.ne']
    linarith
  refine dist_le_of_one_sub_mul_le _ _ fun π => ?_
  rw [← hlast_eq π, ← jointTopToRandom_map_fst, PMF.map_apply, tsum_fintype]
  have hle_enn : μ (π, Fin.last n) ≤
      ∑ p : Equiv.Perm (Fin n) × Fin (n + 1),
        @ite ℝ≥0∞ (π = p.1) (Classical.propDecidable _) (μ p) 0 := by
    have hsingle := Finset.single_le_sum
      (f := fun p : Equiv.Perm (Fin n) × Fin (n + 1) =>
        @ite ℝ≥0∞ (π = p.1) (Classical.propDecidable _) (μ p) 0)
      (fun _ _ => zero_le) (Finset.mem_univ (π, Fin.last n))
    simpa using hsingle
  have hsum_ne_top :
      (∑ p : Equiv.Perm (Fin n) × Fin (n + 1),
        @ite ℝ≥0∞ (π = p.1) (Classical.propDecidable _) (μ p) 0) ≠ ⊤ := by
    refine ENNReal.sum_ne_top.mpr fun p _ => ?_
    split_ifs
    · exact μ.apply_ne_top p
    · exact ENNReal.zero_ne_top
  exact ENNReal.toReal_mono hsum_ne_top hle_enn

/-! ### Part 2: Transition Probabilities, Expected Time `E[τ] = n * H_n`, and Asymptotics -/

/-- Explicit transition probabilities of the bottom-card stage Markov chain. -/
theorem stageChain_step_apply {n : ℕ} [NeZero n] (s t : Fin (n + 1)) :
    ((stageChain n s) t).toReal =
      if s.1 < n then
        if t = s then (n - 1 - s.1 : ℝ) / n
        else if t.1 = s.1 + 1 then (s.1 + 1 : ℝ) / n
        else 0
      else if t = s then 1 else 0 := by
  have hn_ne : n ≠ 0 := NeZero.ne n
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_ne
  rw [stageChain, PMF.map_apply, tsum_fintype]
  rw [ENNReal.toReal_sum fun j _ => by
    split_ifs
    · exact (PMF.uniformOfFintype (Fin n)).apply_ne_top j
    · exact ENNReal.zero_ne_top]
  have hsum_card :
      ∑ j : Fin n, (@ite ℝ≥0∞ (t = stageStep n s j) (Classical.propDecidable _)
          ((PMF.uniformOfFintype (Fin n)) j) 0).toReal =
        ((Finset.univ.filter fun j : Fin n => stageStep n s j = t).card : ℝ) * (n : ℝ)⁻¹ := by
    rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : stageStep n s j = t
    · simp [h, PMF.uniformOfFintype_apply]
    · have h' : t ≠ stageStep n s j := Ne.symm h
      simp [h, h']
  rw [hsum_card]
  by_cases hsn : s.1 < n
  · simp only [hsn, ↓reduceIte]
    by_cases hts : t = s
    · subst hts
      simp only [↓reduceIte]
      have hcard : (Finset.univ.filter fun j : Fin n => stageStep n t j = t).card =
          n - 1 - t.1 := by
        have hfilt : (Finset.univ.filter fun j : Fin n => stageStep n t j = t) =
            Finset.univ.filter fun j : Fin n => j.1 < n - 1 - t.1 := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, stageStep, hsn, ↓reduceDIte]
          constructor
          · intro h
            by_contra hge; push Not at hge
            simp only [hge, ↓reduceIte] at h
            have hval := congrArg Fin.val h
            change t.1 + 1 = t.1 at hval
            omega
          · intro hlt
            have hge : ¬ n - 1 - t.1 ≤ j.1 := by omega
            simp [hge]
        rw [hfilt]
        have hbi : (Finset.univ.filter fun j : Fin n => j.1 < n - 1 - t.1).card =
            (Finset.range (n - 1 - t.1)).card := by
          refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
          · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact Finset.mem_range.mpr hj
          · intro a _ b _ hab; exact Fin.ext hab
          · intro m hm
            rw [Finset.mem_range] at hm
            exact ⟨⟨m, by omega⟩, by simp [hm], rfl⟩
        rw [hbi, Finset.card_range]
      rw [hcard, div_eq_mul_inv]
      have hsub : ((n - 1 - t.1 : ℕ) : ℝ) = (n : ℝ) - 1 - (t.1 : ℝ) := by
        have h2 : (n - 1 - t.1 : ℕ) + (1 + t.1) = n := by omega
        have h3 : ((n - 1 - t.1 : ℕ) : ℝ) + (1 + (t.1 : ℝ)) = (n : ℝ) := by
          exact_mod_cast h2
        linarith
      rw [hsub]
    · simp only [hts, ↓reduceIte]
      by_cases hsucc : t.1 = s.1 + 1
      · simp only [hsucc, ↓reduceIte]
        have hcard : (Finset.univ.filter fun j : Fin n => stageStep n s j = t).card =
            s.1 + 1 := by
          have hfilt : (Finset.univ.filter fun j : Fin n => stageStep n s j = t) =
              Finset.univ.filter fun j : Fin n => n - 1 - s.1 ≤ j.1 := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, stageStep, hsn, ↓reduceDIte]
            constructor
            · intro h
              by_contra hlt
              simp only [hlt, ↓reduceIte] at h
              exact hts h.symm
            · intro hge
              simp only [hge, ↓reduceIte]
              exact Fin.ext hsucc.symm
          rw [hfilt]
          have hbi : (Finset.univ.filter fun j : Fin n => n - 1 - s.1 ≤ j.1).card =
              (Finset.Ico (n - 1 - s.1) n).card := by
            refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
            · intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              exact Finset.mem_Ico.mpr ⟨hj, j.2⟩
            · intro a _ b _ hab; exact Fin.ext hab
            · intro m hm
              rw [Finset.mem_Ico] at hm
              exact ⟨⟨m, hm.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.1⟩, rfl⟩
          rw [hbi, Nat.card_Ico]; omega
        rw [hcard, div_eq_mul_inv]
        push_cast; rfl
      · simp only [hsucc, ↓reduceIte]
        have hempty : (Finset.univ.filter fun j : Fin n => stageStep n s j = t) = ∅ := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, stageStep, hsn, ↓reduceDIte]
          split_ifs
          · intro h; exact hsucc (congrArg Fin.val h).symm
          · intro h; exact hts h.symm
        simp [hempty]
  · simp only [hsn, ↓reduceIte]
    by_cases hts : t = s
    · subst hts
      have hall : (Finset.univ.filter fun j : Fin n => stageStep n t j = t) = Finset.univ := by
        ext j; simp [stageStep, hsn]
      simp [hall, hn]
    · have hempty : (Finset.univ.filter fun j : Fin n => stageStep n s j = t) = ∅ := by
        ext j; simp [stageStep, hsn, Ne.symm hts]
      simp [hts, hempty]

private lemma stageChain_pow_apply_last_add_sum {n : ℕ} [NeZero n] (k : ℕ) :
    strongUniformTail n k = ∑ s : Fin n, (((stageChain n ^ k) 0) s.castSucc).toReal := by
  have htot : ∑ s : Fin (n + 1), (((stageChain n ^ k) 0) s).toReal = 1 := by
    rw [← ENNReal.toReal_one, ← ((stageChain n ^ k) 0).tsum_coe, tsum_fintype,
      ENNReal.toReal_sum fun s _ => ((stageChain n ^ k) 0).apply_ne_top s]
  rw [Fin.sum_univ_castSucc] at htot
  rw [strongUniformTail]
  linarith

private lemma stageChain_pow_rec {n : ℕ} [NeZero n] (k : ℕ) (s : Fin n) :
    (((stageChain n ^ (k + 1)) 0) s.castSucc).toReal =
      (1 - ((s.1 + 1 : ℕ) : ℝ) / n) * (((stageChain n ^ k) 0) s.castSucc).toReal +
        if h : 0 < s.1 then
          ((s.1 : ℝ) / n) * (((stageChain n ^ k) 0) ⟨s.1 - 1, by omega⟩).toReal
        else 0 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [MarkovChain.pow_succ_apply, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun r _ => ENNReal.mul_ne_top (((stageChain n ^ k) 0).apply_ne_top r)
      ((stageChain n r).apply_ne_top _)]
  simp_rw [ENNReal.toReal_mul, stageChain_step_apply]
  have h1 : ((n : ℝ) - 1 - (s.1 : ℝ)) / n = 1 - ((s.1 + 1 : ℕ) : ℝ) / n := by
    push_cast; field_simp [hn]; ring
  by_cases hs0 : 0 < s.1
  · simp only [hs0, ↓reduceDIte]
    let p : Fin (n + 1) := ⟨s.1 - 1, by omega⟩
    have hne : s.castSucc ≠ p := by
      intro h; have := congrArg Fin.val h; simp [p] at this; omega
    rw [Finset.sum_eq_add s.castSucc p hne]
    · have hs_lt : s.castSucc.1 < n := s.2
      have hp_lt : p.1 < n := by simp [p]; omega
      have hps : s.castSucc.1 = p.1 + 1 := by simp [p]; omega
      have hp_cast : ((p.1 : ℝ) + 1) = (s.1 : ℝ) := by
        have : p.1 + 1 = s.1 := by simp [p]; omega
        exact_mod_cast this
      have hcs_val : (s.castSucc.1 : ℝ) = (s.1 : ℝ) := rfl
      rw [ite_eq_left hs_lt, ite_eq_left rfl, hcs_val, h1,
        ite_eq_left hp_lt, ite_eq_right hne, ite_eq_left hps, hp_cast]
      ring
    · intro r _ hr
      have hr1 : r ≠ s.castSucc := hr.1
      have hr2 : r ≠ p := hr.2
      by_cases hrn : r.1 < n
      · have hr_ne : s.castSucc ≠ r := hr1.symm
        have hr_succ : s.castSucc.1 ≠ r.1 + 1 := fun h => by
          apply hr2
          apply Fin.ext
          change r.1 = s.1 - 1
          change s.1 = r.1 + 1 at h
          omega
        rw [ite_eq_left hrn, ite_eq_right hr_ne, ite_eq_right hr_succ, mul_zero]
      · simp [hrn, hr1.symm]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · simp only [hs0, ↓reduceDIte, add_zero]
    rw [Finset.sum_eq_single s.castSucc]
    · have hs_lt : s.castSucc.1 < n := s.2
      have hcs_val : (s.castSucc.1 : ℝ) = (s.1 : ℝ) := rfl
      rw [ite_eq_left hs_lt, ite_eq_left rfl, hcs_val, h1]
      ring
    · intro r _ hr
      by_cases hrn : r.1 < n
      · have hr_ne : s.castSucc ≠ r := hr.symm
        have hr_succ : s.castSucc.1 ≠ r.1 + 1 := by
          change s.1 ≠ r.1 + 1
          omega
        rw [ite_eq_left hrn, ite_eq_right hr_ne, ite_eq_right hr_succ, mul_zero]
      · simp [hrn, hr.symm]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim

private lemma stageChain_stage_summable_and_tsum {n : ℕ} [NeZero n] :
    ∀ (m : ℕ) (hm : m < n),
      Summable (fun k => (((stageChain n ^ k) 0) ⟨m, by omega⟩).toReal) ∧
        ∑' k : ℕ, (((stageChain n ^ k) 0) ⟨m, by omega⟩).toReal = (n : ℝ) / (m + 1) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  intro m
  induction m with
  | zero =>
    intro hm
    let q : ℝ := 1 - 1 / (n : ℝ)
    have hq_nonneg : 0 ≤ q := by
      dsimp [q]; rw [sub_nonneg, div_le_one hn_pos]
      exact_mod_cast Nat.succ_le_of_lt (NeZero.pos n)
    have hq_lt : q < 1 := by
      dsimp [q]; linarith [div_pos one_pos hn_pos]
    have hval : ∀ k : ℕ, (((stageChain n ^ k) 0) ⟨0, by omega⟩).toReal = q ^ k := by
      intro k
      induction k with
      | zero =>
        simp [MarkovChain.one_apply, PMF.pure_apply,
          show (⟨0, by omega⟩ : Fin (n + 1)) = 0 from rfl]
      | succ k ihk =>
        have hrec := stageChain_pow_rec (n := n) k ⟨0, hm⟩
        have hcs : (⟨0, hm⟩ : Fin n).castSucc = ⟨0, by omega⟩ := rfl
        rw [hcs] at hrec
        simp only [Nat.zero_add, Nat.cast_one, lt_self_iff_false, ↓reduceDIte, add_zero] at hrec
        rw [hrec, ihk, pow_succ']
    simp_rw [hval]
    refine ⟨summable_geometric_of_lt_one hq_nonneg hq_lt, ?_⟩
    rw [tsum_geometric_of_lt_one hq_nonneg hq_lt]
    dsimp [q]
    field_simp [hn_pos.ne']
    ring
  | succ m ihm =>
    intro hm
    have hm_prev : m < n := by omega
    obtain ⟨hsum_prev, htsum_prev⟩ := ihm hm_prev
    let f : ℕ → ℝ := fun k => (((stageChain n ^ k) 0) ⟨m + 1, by omega⟩).toReal
    let g : ℕ → ℝ := fun k => (((stageChain n ^ k) 0) ⟨m, by omega⟩).toReal
    let q : ℝ := 1 - ((m + 2 : ℕ) : ℝ) / n
    let r : ℝ := ((m + 1 : ℕ) : ℝ) / n
    have hf_nonneg : ∀ k, 0 ≤ f k := fun _ => ENNReal.toReal_nonneg
    have hg_nonneg : ∀ k, 0 ≤ g k := fun _ => ENNReal.toReal_nonneg
    have h1mq_pos : 0 < 1 - q := by
      dsimp [q]; rw [sub_sub_cancel]; positivity
    have hzero : f 0 = 0 := by
      simp [f, MarkovChain.one_apply, PMF.pure_apply,
        show (⟨m + 1, by omega⟩ : Fin (n + 1)) ≠ 0 from fun h => by simp [Fin.ext_iff] at h]
    have hstep : ∀ k : ℕ, f (k + 1) = q * f k + r * g k := by
      intro k
      have hrec := stageChain_pow_rec (n := n) k ⟨m + 1, hm⟩
      have hcs : (⟨m + 1, hm⟩ : Fin n).castSucc = ⟨m + 1, by omega⟩ := rfl
      rw [hcs] at hrec
      have hm_eq : ((m + 1 + 1 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) := by push_cast; ring
      have hpos : 0 < m + 1 := Nat.zero_lt_succ m
      have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
      change f (k + 1) =
        (1 - ((m + 1 + 1 : ℕ) : ℝ) / n) * f k +
          if h : 0 < m + 1 then
            ((m + 1 : ℕ) : ℝ) / n * (((stageChain n ^ k) 0) ⟨m + 1 - 1, by omega⟩).toReal
          else 0 at hrec
      rw [hrec, dite_eq_left hpos, hm_eq]
      simp only [q, r, g, hsub]
    have hsum_curr : Summable f := by
      refine summable_of_sum_range_le (c := r * (∑' k, g k) / (1 - q)) hf_nonneg fun N => ?_
      have hsum_eq :
          ∑ k ∈ Finset.range N, f (k + 1) =
            q * ∑ k ∈ Finset.range N, f k + r * ∑ k ∈ Finset.range N, g k := by
        simp_rw [hstep]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hshift :
          ∑ k ∈ Finset.range N, f (k + 1) + f 0 = ∑ k ∈ Finset.range N, f k + f N := by
        rw [← Finset.sum_range_succ', ← Finset.sum_range_succ]
      have hfg_le : ∑ k ∈ Finset.range N, g k ≤ ∑' k, g k :=
        hsum_prev.sum_le_tsum (Finset.range N) (fun k _ => hg_nonneg k)
      have hr_nonneg : 0 ≤ r := by positivity
      have hmul : (1 - q) * ∑ k ∈ Finset.range N, f k ≤ r * ∑' k, g k := by
        have h1 : (1 - q) * ∑ k ∈ Finset.range N, f k + f N = r * ∑ k ∈ Finset.range N, g k := by
          linarith
        nlinarith [hf_nonneg N, mul_le_mul_of_nonneg_left hfg_le hr_nonneg]
      rwa [le_div_iff₀' h1mq_pos]
    refine ⟨hsum_curr, ?_⟩
    have htsum_eq : ∑' k, f k = q * ∑' k, f k + r * ∑' k, g k := by
      calc
        ∑' k, f k = f 0 + ∑' k, f (k + 1) := hsum_curr.tsum_eq_zero_add
        _ = ∑' k, (q * f k + r * g k) := by rw [hzero, zero_add]; simp_rw [hstep]
        _ = (∑' k, q * f k) + ∑' k, r * g k :=
          (hsum_curr.mul_left q).tsum_add (hsum_prev.mul_left r)
        _ = q * ∑' k, f k + r * ∑' k, g k := by rw [tsum_mul_left, tsum_mul_left]
    have hmul : (1 - q) * ∑' k, f k = r * ((n : ℝ) / (m + 1)) := by
      rw [← htsum_prev]; linarith
    dsimp [q, r] at hmul
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    have hm2 : ((m : ℝ) + 2) ≠ 0 := by positivity
    push_cast at hmul ⊢
    field_simp [hn_pos.ne', hm1, hm2] at hmul ⊢
    linarith

/-- **Theorem 1 (Aldous--Diaconis, part 2; `eq:classical_bound`, `main.tex:314`)**:
The expected strong uniform time satisfies $\mathbb{E}[\tau] = n \cdot H_n$. -/
theorem aldous_diaconis_expected_time (n : ℕ) [NeZero n] :
    expectedStrongUniformTime n = (n : ℝ) * (harmonic n : ℝ) := by
  unfold expectedStrongUniformTime
  simp_rw [stageChain_pow_apply_last_add_sum]
  have hs_sum : ∀ s : Fin n,
      Summable (fun k : ℕ => (((stageChain n ^ k) 0) s.castSucc).toReal) := fun s =>
    (stageChain_stage_summable_and_tsum s.1 s.2).1
  rw [Summable.tsum_finsetSum (fun s _ => hs_sum s)]
  have hterm : ∀ s : Fin n,
      (∑' k : ℕ, (((stageChain n ^ k) 0) s.castSucc).toReal) = (n : ℝ) / (s.1 + 1) := by
    intro s
    exact (stageChain_stage_summable_and_tsum s.1 s.2).2
  simp_rw [hterm, div_eq_mul_inv, ← Finset.mul_sum]
  congr 1
  rw [harmonic_eq_sum_Icc, Rat.cast_sum]
  refine Finset.sum_bij (fun s _ => s.1 + 1) ?_ ?_ ?_ ?_
  · intro s _; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro a _ b _ hab; exact Fin.ext (by omega)
  · intro m hm
    rw [Finset.mem_Icc] at hm
    exact ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
  · intro s _; push_cast; rfl

/-- **Theorem 1 (Aldous--Diaconis, asymptotic part; `eq:classical_bound`, `main.tex:314`)**:
$\mathbb{E}[\tau] / (n \ln n) \to 1$ as $n \to \infty$. -/
theorem aldous_diaconis_expected_time_asymp :
    Tendsto (fun n : ℕ =>
      if h : n = 0 then (0 : ℝ)
      else
        have : NeZero n := ⟨h⟩
        expectedStrongUniformTime n / ((n : ℝ) * Real.log n))
      atTop (𝓝 1) := by
  have hlog_top : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / Real.log (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog_top
  have hupper : Tendsto (fun n : ℕ => (1 : ℝ) + 1 / Real.log (n : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hne : n ≠ 0 := by omega
    have : NeZero n := ⟨hne⟩
    simp only [hne, ↓reduceDIte, aldous_diaconis_expected_time]
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    rw [mul_div_mul_left _ _ hn_pos.ne', one_le_div hlog_pos]
    calc
      Real.log (n : ℝ) ≤ Real.log ((n : ℝ) + 1) :=
        Real.log_le_log hn_pos (by linarith)
      _ = Real.log ↑(n + 1) := by push_cast; rfl
      _ ≤ (harmonic n : ℝ) := log_add_one_le_harmonic n
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hne : n ≠ 0 := by omega
    have : NeZero n := ⟨hne⟩
    simp only [hne, ↓reduceDIte, aldous_diaconis_expected_time]
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    rw [mul_div_mul_left _ _ hn_pos.ne']
    calc
      (harmonic n : ℝ) / Real.log (n : ℝ)
          ≤ (1 + Real.log (n : ℝ)) / Real.log (n : ℝ) := by
        gcongr
        exact harmonic_le_one_add_log n
      _ = 1 + 1 / Real.log (n : ℝ) := by field_simp [hlog_pos.ne']; ring

end Papers.arxiv_2606_13034
