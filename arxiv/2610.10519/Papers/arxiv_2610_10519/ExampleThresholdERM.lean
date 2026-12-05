module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Luka Radić, Vikrant Singhal, Amartya Sanyal,
"Why Forget-Only Unlearning Needs Memorization", arXiv:2610.10519 (v1),
https://arxiv.org/abs/2610.10519. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv-2610.10519/README.md.
-/


public import Papers.arxiv_2610_10519.ConditionalSupportBound

/-!
# Proposition 4.4: Memorization Lower Bound for Canonical Threshold ERM

This module formalizes Proposition 4.4 (`\label{pp:canonical-thresholds}`,
`section_examples-disc.tex` lines 40–70, `appendix_example_proofs.tex` lines 1–61) of Radić,
Singhal, and Sanyal, *Why Forget-Only Unlearning Needs Memorization* (`arXiv:2610.10519`).

## Main declarations

* `Papers.«arxiv-2610.10519».canonicalThresholdERM`: leftmost positive-label threshold ERM
  learner on $\mathcal{X} = \mathrm{Fin}\, N$.
* `Papers.«arxiv-2610.10519».canonicalThresholdERM_memorization_lb`: lower bound
  $I(M; S) \ge m(\log(N/n) - \beta_q \log(N/n - 1) - h(\beta_q))$ together with the bare
  mutual information $I(M; S)_{\mathrm{bare}} = \log(N/n)$.

## Source correspondence

* `section_examples-disc.tex`:
  - `\label{pp:canonical-thresholds}` (Proposition 4.4, lines 40–70).
* `appendix_example_proofs.tex`:
  - Proof of Proposition 4.4 (lines 1–61).

## Formalization notes

None.
-/

public section

open scoped BigOperators ENNReal NNReal
open InformationTheory
open MeasureTheory ProbabilityTheory Set InformationTheory

namespace Papers.arxiv_2610_10519

/-! ### 2. Proposition 4.4 — Canonical threshold ERM (`\label{pp:canonical-thresholds}`) -/

section CanonicalThresholdERM

/-- The canonical threshold ERM learner on $\mathcal{X} = \mathrm{Fin}\, N$ with binary labels
$\{0, 1\}$ (`Bool`): returns the smallest positive coordinate `x.val` (as an element of
`Fin (N + 1)`), or `Fin.last N` ($N + 1$) if there is no positive example
(`section_examples-disc.tex` lines 42–44). -/
noncomputable def canonicalThresholdERM (N : ℕ) (D : Multiset (Fin N × Bool)) : Fin (N + 1) := by
  classical
  let posFin : Finset (Fin (N + 1)) :=
    (D.filter fun p ↦ p.2 = true).toFinset.image (fun p ↦ ⟨p.1.val, Nat.lt_succ_of_lt p.1.isLt⟩)
  exact if h : posFin.Nonempty then posFin.min' h else Fin.last N

/-- **Proposition 4.4 (`\label{pp:canonical-thresholds}`)**:
for $n \ge 2m$ ($m \ge 1$), $q \ge 2$, and $N = nq$, there exist a distribution $\mathcal{P}_S$
over realizable threshold samples of size $n$ and deletion requests $U_1, \dots, U_m$ of size $m$
such that:
1. every sample in the support has size $n$ and is realizable by a threshold classifier, and every
   deletion request $U_i(\omega) \le S(\omega)$ has size $m$;
2. every forget-only unlearning algorithm `(learn, unlearn)` over arbitrary measurable state space
   `W_mem` realizing `canonicalThresholdERM N` (`(learn D).real (proj ⁻¹' {f D}) = 1`) and
   satisfying $(\alpha, \varepsilon)$-Rényi unlearning at size $n$ up to budget $m$ and
   empty-request utility $\eta$ obeys
   $$I(M; S) \ge m\Bigl(\log \frac{N}{n} - \beta_q \log\Bigl(\frac{N}{n} - 1\Bigr) -
   h(\beta_q)\Bigr);$$
3. the bare canonical ERM output $M_{\mathrm{bare}} = \mathcal{A}_{\mathrm{ERM}}(S)$ obeys
   $I(M_{\mathrm{bare}}; S) = \log(N / n)$. -/
theorem canonicalThresholdERM_memorization_lb {n m q : ℕ} (hm : 1 ≤ m) (hnm : 2 * m ≤ n)
    (hq : 2 ≤ q) {α ε η : ℝ} (hα : 1 < α) (hε : 0 ≤ ε) (hη0 : 0 ≤ η)
    {W_mem : Type*} [MeasurableSpace W_mem]
    (proj : W_mem → Fin (n * q + 1)) (hproj : Measurable proj)
    (learn : Multiset (Fin (n * q) × Bool) → Measure W_mem) [∀ D, IsProbabilityMeasure (learn D)]
    (htrain_proj : ∀ D : Multiset (Fin (n * q) × Bool),
      (learn D).real (proj ⁻¹' {canonicalThresholdERM (n * q) D}) = 1)
    (unlearn : Multiset (Fin (n * q) × Bool) → Kernel W_mem (Fin (n * q + 1)))
    [∀ U, IsMarkovKernel (unlearn U)]
    (hru : IsStatefulRenyiUnlearningAtSize n m α ε learn unlearn)
    (hutil : ∀ m_mem : W_mem, (unlearn 0 m_mem).real {w' | w' ≠ proj m_mem} ≤ η) :
    let N := n * q
    let sampleOf : (Fin n → Fin q) → Multiset (Fin N × Bool) := fun ω ↦
      (Finset.univ : Finset (Fin n)).val.map fun j ↦
        (⟨j.val * q + (ω j).val, by dsimp only [N]; nlinarith [j.isLt, (ω j).isLt]⟩,
          decide (m - 1 ≤ j.val))
    let reqOf : Fin m → (Fin n → Fin q) → Multiset (Fin N × Bool) := fun i ω ↦
      ((Finset.univ.filter fun j : Fin n ↦
        j.val ≤ m - 2 - i.val ∧ i.val + 1 ≤ m - 1 ∨
        (m - 1 ≤ j.val ∧ j.val ≤ m - 1 + i.val)).val).map fun j ↦
        (⟨j.val * q + (ω j).val, by dsimp only [N]; nlinarith [j.isLt, (ω j).isLt]⟩,
          decide (m - 1 ≤ j.val))
    let barBeta := min 1 (Real.exp (((α - 1) / α) * ε) * η ^ ((α - 1) / α))
    let βq := clippedRecoveryError q barBeta
    let P :=
      let _ : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
      sampleModelMeasure sampleOf learn
    (∀ ω : Fin n → Fin q, (sampleOf ω).card = n) ∧
    (∀ (i : Fin m) (ω : Fin n → Fin q), reqOf i ω ≤ sampleOf ω ∧ (reqOf i ω).card = m) ∧
    (∀ ω : Fin n → Fin q, ∃ θ : Fin (N + 1),
      ∀ p ∈ sampleOf ω, p.2 = decide (θ.val ≤ p.1.val)) ∧
    ((m : ℝ) * (Real.log ((N : ℝ) / (n : ℝ)) -
      βq * Real.log ((N : ℝ) / (n : ℝ) - 1) - Real.binEntropy βq) ≤
      (mutualInfoRV Prod.snd Prod.fst P).toReal) ∧
    ((mutualInfoRV (fun z ↦ canonicalThresholdERM N (sampleOf z.1)) Prod.fst P).toReal =
      Real.log ((N : ℝ) / (n : ℝ))) := by
  intro N sampleOf reqOf barBeta βq P
  let pt : (Fin n → Fin q) → Fin n → Fin (N + 1) := fun ω j ↦
    ⟨j.val * q + (ω j).val,
      Nat.lt_succ_of_lt (by dsimp only [N]; nlinarith [j.isLt, (ω j).isLt])⟩
  have hq_pos : 0 < q := by omega
  have hn_pos : 0 < n := by omega
  let _ : Nonempty (Fin q) := ⟨⟨0, hq_pos⟩⟩
  have hratio : (N : ℝ) / (n : ℝ) = (q : ℝ) := by
    dsimp [N]; push_cast
    exact mul_div_cancel_left₀ (q : ℝ) (Nat.cast_ne_zero.mpr hn_pos.ne')
  have hcard : ∀ ω, (sampleOf ω).card = n := fun ω ↦ by simp [sampleOf]
  have hreq_le : ∀ i ω, reqOf i ω ≤ sampleOf ω := fun i ω ↦ by
    dsimp [reqOf, sampleOf]
    refine Multiset.map_le_map (Multiset.le_iff_count.2 fun j ↦ ?_)
    simp only [Multiset.count_filter]
    split_ifs <;> omega
  have hreq_card : ∀ i ω, (reqOf i ω).card = m := fun i ω ↦ by
    dsimp [reqOf]
    rw [Multiset.card_map]
    change (Finset.univ.filter fun j : Fin n ↦
      j.val ≤ m - 2 - i.val ∧ i.val + 1 ≤ m - 1 ∨
      (m - 1 ≤ j.val ∧ j.val ≤ m - 1 + i.val)).card = m
    let S₁ := Finset.univ.filter fun j : Fin n ↦ j.val ≤ m - 2 - i.val ∧ i.val + 1 ≤ m - 1
    let S₂ := Finset.univ.filter fun j : Fin n ↦ m - 1 ≤ j.val ∧ j.val ≤ m - 1 + i.val
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter.2 fun j _ h1 h2 ↦ by omega
    have hunion : (Finset.univ.filter fun j : Fin n ↦
        j.val ≤ m - 2 - i.val ∧ i.val + 1 ≤ m - 1 ∨
        (m - 1 ≤ j.val ∧ j.val ≤ m - 1 + i.val)) = S₁ ∪ S₂ := by
      ext j; simp [S₁, S₂]
    rw [hunion, Finset.card_union_of_disjoint hdisj]
    have hS₁ : S₁ = (Finset.range (if i.val + 1 ≤ m - 1 then m - 1 - i.val else 0)).attachFin
        (fun x hx ↦ by rw [Finset.mem_range] at hx; split_ifs at hx <;> omega) := by
      ext j
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_attachFin,
        Finset.mem_range]
      split_ifs <;> omega
    have hS₂ : S₂ = (Finset.Icc (m - 1) (m - 1 + i.val)).attachFin
        (fun x hx ↦ by rw [Finset.mem_Icc] at hx; omega) := by
      ext j
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_attachFin,
        Finset.mem_Icc]
    rw [hS₁, hS₂, Finset.card_attachFin, Finset.card_attachFin, Finset.card_range, Nat.card_Icc]
    split_ifs <;> omega
  have hW_full : ∀ ω, canonicalThresholdERM N (sampleOf ω) = pt ω ⟨m - 1, by omega⟩ := by
    intro ω
    classical
    dsimp [canonicalThresholdERM, sampleOf, pt]
    have hnonempty : ((Finset.univ.val.map fun j : Fin n ↦
        ((⟨j.val * q + (ω j).val,
          by dsimp only [N]; nlinarith [j.isLt, (ω j).isLt]⟩ : Fin N),
          decide (m - 1 ≤ j.val))).filter
        fun p ↦ p.2 = true).toFinset.image
        (fun p ↦ (⟨p.1.val, Nat.lt_succ_of_lt p.1.isLt⟩ : Fin (N + 1))) |>.Nonempty := by
      have hmn : m - 1 + 1 ≤ n := by omega
      refine ⟨⟨(m - 1) * q + (ω ⟨m - 1, by omega⟩).val,
        Nat.lt_succ_of_lt
          (by dsimp only [N]; nlinarith [hmn, (ω ⟨m - 1, by omega⟩).isLt])⟩, ?_⟩
      simp only [Finset.mem_image, Multiset.mem_toFinset, Multiset.mem_filter, Multiset.mem_map,
        Finset.mem_val, Finset.mem_univ, true_and]
      exact ⟨_, ⟨⟨⟨m - 1, by omega⟩, rfl⟩, by simp⟩, rfl⟩
    rw [dite_eq_left hnonempty]
    refine le_antisymm ?_ ?_
    · refine Finset.min'_le _ _ ?_
      simp only [Finset.mem_image, Multiset.mem_toFinset, Multiset.mem_filter, Multiset.mem_map,
        Finset.mem_val, Finset.mem_univ, true_and]
      exact ⟨_, ⟨⟨⟨m - 1, by omega⟩, rfl⟩, by simp⟩, rfl⟩
    · refine Finset.le_min' _ hnonempty _ fun x hx ↦ ?_
      simp only [Finset.mem_image, Multiset.mem_toFinset, Multiset.mem_filter, Multiset.mem_map,
        Finset.mem_val, Finset.mem_univ, true_and] at hx
      obtain ⟨p, ⟨⟨j, rfl⟩, hdec⟩, rfl⟩ := hx
      simp only [decide_eq_true_eq] at hdec
      change (m - 1) * q + (ω ⟨m - 1, by omega⟩).val ≤ j.val * q + (ω j).val
      by_cases hjeq : j = ⟨m - 1, by omega⟩
      · simp only [hjeq, le_rfl]
      · have hlt : m - 1 < j.val := lt_of_le_of_ne hdec (fun h ↦ hjeq (Fin.ext h.symm))
        nlinarith [(ω ⟨m - 1, by omega⟩).isLt]
  have hW_ret : ∀ (i : Fin m) (ω : Fin n → Fin q),
      canonicalThresholdERM N (retainedDataset (sampleOf ω) (reqOf i ω)) =
        pt ω ⟨m + i.val, by omega⟩ := by
    intro i ω
    classical
    rw [retainedDataset_eq_sub]
    dsimp [canonicalThresholdERM, sampleOf, reqOf, pt]
    have hmem_pos : ∀ j : Fin n,
        ((⟨j.val * q + (ω j).val, by dsimp only [N]; nlinarith [j.isLt, (ω j).isLt]⟩ : Fin N),
          decide (m - 1 ≤ j.val)) ∈
          (Finset.univ.val.map fun j' : Fin n ↦
            ((⟨j'.val * q + (ω j').val,
              by dsimp only [N]; nlinarith [j'.isLt, (ω j').isLt]⟩ : Fin N),
              decide (m - 1 ≤ j'.val))) -
          ((Finset.univ.filter fun j' : Fin n ↦
            j'.val ≤ m - 2 - i.val ∧ i.val + 1 ≤ m - 1 ∨
            (m - 1 ≤ j'.val ∧ j'.val ≤ m - 1 + i.val)).val.map fun j' : Fin n ↦
            ((⟨j'.val * q + (ω j').val,
              by dsimp only [N]; nlinarith [j'.isLt, (ω j').isLt]⟩ : Fin N),
              decide (m - 1 ≤ j'.val))) ↔
        ¬ (j.val ≤ m - 2 - i.val ∧ i.val + 1 ≤ m - 1 ∨ (m - 1 ≤ j.val ∧ j.val ≤ m - 1 + i.val)) :=
        by
      intro j
      have hinj : Function.Injective (fun j' : Fin n ↦
          ((⟨j'.val * q + (ω j').val,
            by dsimp only [N]; nlinarith [j'.isLt, (ω j').isLt]⟩ : Fin N),
            decide (m - 1 ≤ j'.val))) := by
        intro a b hab
        have hval := congrArg (fun p : Fin N × Bool ↦ p.1.val) hab
        dsimp at hval
        ext
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · nlinarith [(ω a).isLt]
        · nlinarith [(ω b).isLt]
      rw [← Multiset.count_pos, Multiset.count_sub,
        Multiset.count_map_eq_count' _ _ hinj, Multiset.count_map_eq_count' _ _ hinj,
        Multiset.count_eq_one_of_mem (Finset.univ : Finset (Fin n)).nodup (Finset.mem_univ j),
        Finset.filter_val, Multiset.count_filter,
        Multiset.count_eq_one_of_mem (Finset.univ : Finset (Fin n)).nodup (Finset.mem_univ j)]
      split_ifs with hp
      · exact iff_of_false (by omega) (not_not.mpr hp)
      · exact iff_of_true (by omega) hp
    have hnonempty : (((Finset.univ.val.map fun j' : Fin n ↦
        ((⟨j'.val * q + (ω j').val,
          by dsimp only [N]; nlinarith [j'.isLt, (ω j').isLt]⟩ : Fin N),
          decide (m - 1 ≤ j'.val))) -
        ((Finset.univ.filter fun j' : Fin n ↦
          j'.val ≤ m - 2 - i.val ∧ i.val + 1 ≤ m - 1 ∨
          (m - 1 ≤ j'.val ∧ j'.val ≤ m - 1 + i.val)).val.map fun j' : Fin n ↦
          ((⟨j'.val * q + (ω j').val,
            by dsimp only [N]; nlinarith [j'.isLt, (ω j').isLt]⟩ : Fin N),
            decide (m - 1 ≤ j'.val)))).filter
        fun p ↦ p.2 = true).toFinset.image
        (fun p ↦ (⟨p.1.val, Nat.lt_succ_of_lt p.1.isLt⟩ : Fin (N + 1))) |>.Nonempty := by
      refine ⟨⟨(m + i.val) * q + (ω ⟨m + i.val, by omega⟩).val,
        Nat.lt_succ_of_lt
          (by dsimp only [N]; nlinarith [i.isLt, hnm, (ω ⟨m + i.val, by omega⟩).isLt])⟩, ?_⟩
      simp only [Finset.mem_image, Multiset.mem_toFinset, Multiset.mem_filter]
      refine ⟨_, ⟨(hmem_pos ⟨m + i.val, by omega⟩).2 (by dsimp only; omega), by simp; omega⟩, rfl⟩
    dsimp only [Finset.filter_val] at hnonempty
    rw [dite_eq_left hnonempty]
    refine le_antisymm ?_ ?_
    · refine Finset.min'_le _ _ ?_
      simp only [Finset.mem_image, Multiset.mem_toFinset, Multiset.mem_filter]
      exact ⟨_, ⟨(hmem_pos ⟨m + i.val, by omega⟩).2 (by dsimp only; omega), by simp; omega⟩, rfl⟩
    · refine Finset.le_min' _ _ _ fun x hx ↦ ?_
      simp only [Finset.mem_image, Multiset.mem_toFinset, Multiset.mem_filter] at hx
      obtain ⟨p, ⟨hp_mem, hp_true⟩, rfl⟩ := hx
      have hp_orig := Multiset.mem_of_le (Multiset.sub_le_self _ _) hp_mem
      simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and] at hp_orig
      obtain ⟨j, rfl⟩ := hp_orig
      have hj_not := (hmem_pos j).1 hp_mem
      simp only [decide_eq_true_eq] at hp_true
      have hj_ge : m + i.val ≤ j.val := by omega
      change (m + i.val) * q + (ω ⟨m + i.val, by omega⟩).val ≤ j.val * q + (ω j).val
      by_cases hjeq : j = ⟨m + i.val, by omega⟩
      · simp only [hjeq, le_rfl]
      · have hlt : m + i.val < j.val := lt_of_le_of_ne hj_ge (fun h ↦ hjeq (Fin.ext h.symm))
        nlinarith [(ω ⟨m + i.val, by omega⟩).isLt]
  have hreal : ∀ ω : Fin n → Fin q, ∃ θ : Fin (N + 1),
      ∀ p ∈ sampleOf ω, p.2 = decide (θ.val ≤ p.1.val) := by
    intro ω
    refine ⟨pt ω ⟨m - 1, by omega⟩, fun p hp ↦ ?_⟩
    dsimp [sampleOf] at hp
    simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and] at hp
    obtain ⟨j, rfl⟩ := hp
    dsimp [pt]
    by_cases hm_j : m - 1 ≤ j.val
    · rw [decide_eq_true hm_j, decide_eq_true]
      by_cases hjeq : j.val = m - 1
      · have hjeq' : j = ⟨m - 1, by omega⟩ := Fin.ext hjeq
        rw [hjeq']
      · have hlt : m - 1 < j.val := lt_of_le_of_ne hm_j (fun h ↦ hjeq h.symm)
        nlinarith [(ω ⟨m - 1, by omega⟩).isLt]
    · rw [decide_eq_false hm_j, decide_eq_false]
      push Not at hm_j ⊢
      nlinarith [(ω j).isLt]
  refine ⟨hcard, fun i ω ↦ ⟨hreq_le i ω, hreq_card i ω⟩, hreal, ?_, ?_⟩
  · let cand : ∀ i : Fin m,
        ((Fin i.val → Fin (N + 1)) ×
          (Fin (i.val + 1) → {u : Multiset (Fin N × Bool) // ∃ k ω, reqOf k ω = u})) →
        Fin q → Fin (N + 1) :=
      fun i _ c ↦ ⟨(m + i.val) * q + c.val,
        Nat.lt_succ_of_lt (by dsimp only [N]; nlinarith [i.isLt, c.isLt])⟩
    have hlb := markov_conditional_support_lb_of_uniform hα hε sampleOf hcard
      (canonicalThresholdERM N) reqOf hreq_le (fun i ω ↦ (hreq_card i ω).le)
      proj hproj learn htrain_proj unlearn hru hη0 hutil
      (fun _ ↦ q) (fun _ ↦ by omega) cand
      (fun i ω ↦ ⟨ω ⟨m + i.val, by omega⟩, by rw [hW_ret]⟩)
    have hent_step : ∀ i : Fin m,
        condEntropyRVReal (collapsedTargetVal sampleOf reqOf (canonicalThresholdERM N) i)
          (fun ω ↦ (strictPrefixTuple (Equiv.refl (Fin m))
              (fun k ↦ collapsedTargetVal sampleOf reqOf (canonicalThresholdERM N) k ω) i,
            inclusivePrefixTuple (Equiv.refl (Fin m))
              (fun k ↦ collapsedRequestVal reqOf k ω) i))
          (PMF.uniformFintype (Fin n → Fin q)).toMeasure = Real.log (q : ℝ) := by
      intro i
      let idx_i : Fin n := ⟨m + i.val, by omega⟩
      let embed_i : Fin q → Fin (N + 1) := fun c ↦
        ⟨(m + i.val) * q + c.val, Nat.lt_succ_of_lt (by dsimp only [N]; nlinarith [i.isLt, c.isLt])⟩
      have hembed_inj : Function.Injective embed_i := fun c₁ c₂ h ↦ by
        have hv := congrArg Fin.val h; dsimp [embed_i] at hv; ext; omega
      let embedFin_i : Fin q → CollapsedTarget sampleOf reqOf (canonicalThresholdERM N) :=
        fun c ↦ collapseTarget sampleOf reqOf (canonicalThresholdERM N) (embed_i c)
      have hembedFin_inj : Function.Injective embedFin_i :=
        collapseTarget_comp_injective sampleOf reqOf (canonicalThresholdERM N) hembed_inj fun c ↦
          ⟨i, fun j ↦ if j = idx_i then c else ⟨0, hq_pos⟩, by
            rw [hW_ret]
            simp [pt, embed_i, idx_i]⟩
      let g_i : ({j : Fin n // j ≠ idx_i} → Fin q) →
          ((Fin i.val → CollapsedTarget sampleOf reqOf (canonicalThresholdERM N)) ×
            (Fin (i.val + 1) → CollapsedRequest reqOf)) :=
        fun ω_other ↦
          (fun k : Fin i.val ↦
            let idx_k : {j : Fin n // j ≠ idx_i} := ⟨⟨m + k.val, by omega⟩, by
              intro h; have := congrArg Fin.val h; dsimp [idx_i] at this; omega⟩
            collapseTarget sampleOf reqOf (canonicalThresholdERM N)
              ⟨(m + k.val) * q + (ω_other idx_k).val,
                Nat.lt_succ_of_lt
                  (by dsimp only [N]; nlinarith [k.isLt, i.isLt, hnm, (ω_other idx_k).isLt])⟩,
           fun k : Fin (i.val + 1) ↦
            CollapsedRequest.val
              (((Finset.univ.filter fun j : Fin n ↦
                j.val ≤ m - 2 - k.val ∧ k.val + 1 ≤ m - 1 ∨
                (m - 1 ≤ j.val ∧ j.val ≤ m - 1 + k.val)).val).map fun j ↦
                  if hj : j ≠ idx_i then
                    (⟨j.val * q + (ω_other ⟨j, hj⟩).val,
                      by dsimp only [N]; nlinarith [j.isLt, (ω_other ⟨j, hj⟩).isLt]⟩,
                      decide (m - 1 ≤ j.val))
                  else
                    (⟨0, by dsimp only [N]; nlinarith⟩, false))
              ⟨⟨k.val, by omega⟩,
                fun j ↦ if hj : j ≠ idx_i then ω_other ⟨j, hj⟩ else ⟨0, hq_pos⟩, by
                dsimp [reqOf]
                refine Multiset.map_congr rfl fun j hj ↦ ?_
                simp only [Multiset.mem_filter, Finset.mem_val, Finset.mem_univ, true_and] at hj
                have hne : j ≠ idx_i := by
                  intro h; have := congrArg Fin.val h; dsimp [idx_i] at this; omega
                simp [hne]⟩)
      have hW_eq : collapsedTargetVal sampleOf reqOf (canonicalThresholdERM N) i =
          fun ω ↦ embedFin_i (ω idx_i) := by
        funext ω
        rw [← collapseTarget_target sampleOf reqOf (canonicalThresholdERM N) i ω, hW_ret]
      have hH_eq : (fun ω : Fin n → Fin q ↦ (strictPrefixTuple (Equiv.refl (Fin m))
              (fun k ↦ collapsedTargetVal sampleOf reqOf (canonicalThresholdERM N) k ω) i,
            inclusivePrefixTuple (Equiv.refl (Fin m))
              (fun k ↦ collapsedRequestVal reqOf k ω) i)) =
          fun ω : Fin n → Fin q ↦ g_i (fun j : {j : Fin n // j ≠ idx_i} ↦ ω j.1) := by
        funext ω
        ext1
        · ext k
          simp only [strictPrefixTuple_apply, Equiv.refl_apply, g_i]
          rw [← collapseTarget_target sampleOf reqOf (canonicalThresholdERM N), hW_ret]
        · ext k
          simp only [inclusivePrefixTuple_apply, Equiv.refl_apply, g_i]
          change CollapsedRequest.val (reqOf ⟨k.val, Nat.lt_of_lt_of_le k.isLt
            (Nat.succ_le_of_lt i.isLt)⟩ ω) _ = CollapsedRequest.val _ _
          congr 1
          dsimp only [reqOf]
          refine Multiset.map_congr rfl fun j hj ↦ ?_
          simp only [Finset.mem_val, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have hne : j ≠ idx_i := by
            intro h; have := congrArg Fin.val h; dsimp [idx_i] at this; omega
          simp [hne]
      rw [hW_eq, hH_eq]
      exact condEntropyRVReal_uniform_coord_of_factor hq idx_i embedFin_i hembedFin_inj g_i
    have hsum_eq : (∑ i : Fin m,
        (condEntropyRVReal (collapsedTargetVal sampleOf reqOf (canonicalThresholdERM N) i)
          (fun ω ↦ (strictPrefixTuple (Equiv.refl (Fin m))
              (fun k ↦ collapsedTargetVal sampleOf reqOf (canonicalThresholdERM N) k ω) i,
            inclusivePrefixTuple (Equiv.refl (Fin m))
              (fun k ↦ collapsedRequestVal reqOf k ω) i))
          (PMF.uniformFintype (Fin n → Fin q)).toMeasure -
          if 2 ≤ q then fanoPenalty q (clippedRecoveryError q
            (min 1 (Real.exp (((α - 1) / α) * ε) * η ^ ((α - 1) / α)))) else 0)) =
        (m : ℝ) * (Real.log (q : ℝ) -
          fanoPenalty q (clippedRecoveryError q barBeta)) := by
      trans (∑ _i : Fin m, (Real.log (q : ℝ) - fanoPenalty q (clippedRecoveryError q barBeta)))
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hent_step i, ite_eq_left hq]
      · simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    rw [hsum_eq] at hlb
    rw [hratio]
    convert hlb using 2
    simp only [fanoPenalty_def, βq]; ring
  · dsimp only [P]
    rw [bare_mutualInfo_eq_shannonEntropy sampleOf learn (canonicalThresholdERM N)]
    let idx₀ : Fin n := ⟨m - 1, by omega⟩
    have hmn : m - 1 + 1 ≤ n := by omega
    let embed₀ : Fin q → Fin (N + 1) := fun c ↦
      ⟨(m - 1) * q + c.val, Nat.lt_succ_of_lt (by dsimp only [N]; nlinarith [c.isLt, hmn])⟩
    have hembed₀ : Function.Injective embed₀ := fun c₁ c₂ h ↦ by
      have hv := congrArg Fin.val h; dsimp [embed₀] at hv; ext; omega
    have hW_eq : (fun ω ↦ canonicalThresholdERM N (sampleOf ω)) =
        fun ω ↦ embed₀ (ω idx₀) := by
      funext ω; rw [hW_full]
    rw [hW_eq, ← condEntropyRVReal_const_right (0 : Unit) Measurable.of_discrete.aemeasurable,
      hratio]
    exact condEntropyRVReal_uniform_coord_of_factor hq idx₀ embed₀ hembed₀ (fun _ ↦ ())

/-- **Bare deterministic-learner corollary of Proposition 4.4 (`\label{pp:canonical-thresholds}`)**:
specialization of `canonicalThresholdERM_memorization_lb` to `learn = deterministicLearner
(canonicalThresholdERM (n * q))`, `W_mem = Fin (n * q + 1)`, and `proj = id`. -/
theorem canonicalThresholdERM_memorization_lb_deterministic {n m q : ℕ} (hm : 1 ≤ m)
    (hnm : 2 * m ≤ n) (hq : 2 ≤ q) {α ε η : ℝ} (hα : 1 < α) (hε : 0 ≤ ε)
    (unlearn : Multiset (Fin (n * q) × Bool) → Kernel (Fin (n * q + 1)) (Fin (n * q + 1)))
    [∀ U, IsMarkovKernel (unlearn U)]
    (hru : IsRenyiUnlearningAtSize n m α ε
      (deterministicLearner (canonicalThresholdERM (n * q))) unlearn)
    (hutil : HasDiscreteEmptyRequestUtility η unlearn) :
    let N := n * q
    let sampleOf : (Fin n → Fin q) → Multiset (Fin N × Bool) := fun ω ↦
      (Finset.univ : Finset (Fin n)).val.map fun j ↦
        (⟨j.val * q + (ω j).val, by dsimp only [N]; nlinarith [j.isLt, (ω j).isLt]⟩,
          decide (m - 1 ≤ j.val))
    let reqOf : Fin m → (Fin n → Fin q) → Multiset (Fin N × Bool) := fun i ω ↦
      ((Finset.univ.filter fun j : Fin n ↦
        j.val ≤ m - 2 - i.val ∧ i.val + 1 ≤ m - 1 ∨
        (m - 1 ≤ j.val ∧ j.val ≤ m - 1 + i.val)).val).map fun j ↦
        (⟨j.val * q + (ω j).val, by dsimp only [N]; nlinarith [j.isLt, (ω j).isLt]⟩,
          decide (m - 1 ≤ j.val))
    let barBeta := min 1 (Real.exp (((α - 1) / α) * ε) * η ^ ((α - 1) / α))
    let βq := clippedRecoveryError q barBeta
    let P :=
      let _ : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
      sampleModelMeasure sampleOf (deterministicLearner (canonicalThresholdERM N))
    (∀ ω : Fin n → Fin q, (sampleOf ω).card = n) ∧
    (∀ (i : Fin m) (ω : Fin n → Fin q), reqOf i ω ≤ sampleOf ω ∧ (reqOf i ω).card = m) ∧
    (∀ ω : Fin n → Fin q, ∃ θ : Fin (N + 1),
      ∀ p ∈ sampleOf ω, p.2 = decide (θ.val ≤ p.1.val)) ∧
    ((m : ℝ) * (Real.log ((N : ℝ) / (n : ℝ)) -
      βq * Real.log ((N : ℝ) / (n : ℝ) - 1) - Real.binEntropy βq) ≤
      (mutualInfoRV Prod.snd Prod.fst P).toReal) ∧
    ((mutualInfoRV (fun z ↦ canonicalThresholdERM N (sampleOf z.1)) Prod.fst P).toReal =
      Real.log ((N : ℝ) / (n : ℝ))) := by
  rw [hasDiscreteEmptyRequestUtility_iff] at hutil
  exact canonicalThresholdERM_memorization_lb hm hnm hq hα hε hutil.1
    id measurable_id (deterministicLearner (canonicalThresholdERM (n * q))) (fun D ↦ by
      rw [deterministicLearner_apply, Measure.real, Set.preimage_id,
        Measure.dirac_apply' _ (measurableSet_singleton _),
          Set.indicator_of_mem (Set.mem_singleton _),
        Pi.one_apply, ENNReal.toReal_one])
    unlearn
    (isStatefulRenyiUnlearningAtSize_iff.2 fun S hS U hUS hUm ↦
      isRenyiUnlearningAtSize_iff.1 hru S hS U hUS hUm)
    (fun w ↦ hutil.2.2 w)

end CanonicalThresholdERM

end Papers.arxiv_2610_10519
