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
# Proposition 4.5: Memorization Lower Bound for Top-Coordinate PCA

This module formalizes Proposition 4.5 (`\label{prop:coordinate-pca}`,
`section_examples-disc.tex` lines 73–101, `appendix_example_proofs.tex` lines 68–147) of Radić,
Singhal, and Sanyal, *Why Forget-Only Unlearning Needs Memorization* (`arXiv:2610.10519`).

## Main declarations

* `Papers.«arxiv-2610.10519».topCoordinatePCA`: uncentered top-coordinate PCA learner returning
  the basis index maximizing empirical second moment.
* `Papers.«arxiv-2610.10519».topCoordinatePCA_memorization_lb`: lower bound
  $I(M; S) \ge m(\log(d/n) - \beta_q \log(d/n - 1) - h(\beta_q))$ together with the bare
  mutual information $I(M; S)_{\mathrm{bare}} = \log(d/n)$.

## Source correspondence

* `section_examples-disc.tex`:
  - `\label{prop:coordinate-pca}` (Proposition 4.5, lines 73–101).
* `appendix_example_proofs.tex`:
  - Proof of Proposition 4.5 (lines 68–147).

## Formalization notes

None.
-/

public section

open scoped BigOperators ENNReal NNReal
open InformationTheory
open MeasureTheory ProbabilityTheory Set InformationTheory

namespace Papers.arxiv_2610_10519

/-! ### 3. Proposition 4.5 — Top-coordinate PCA (`\label{prop:coordinate-pca}`) -/

section TopCoordinatePCA

/-- Top-coordinate uncentered PCA learner in dimension $d$: returns the coordinate index
$a \in \mathrm{Fin}\, d$ (representing basis vector $e_a \in \mathbb{R}^d$) maximizing
$\sum_{z \in D} \langle e_a, z \rangle^2$, breaking ties deterministically by smallest index
(`section_examples-disc.tex` lines 74–76, `appendix_example_proofs.tex` lines 85–95). -/
noncomputable def topCoordinatePCA (d : ℕ) (hd : 0 < d)
    (D : Multiset (EuclideanSpace ℝ (Fin d))) : Fin d := by
  classical
  let score : Fin d → ℝ := fun a ↦ (D.map fun z ↦ (z.ofLp a) ^ 2).sum
  let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let maxVal : ℝ :=
    (Finset.univ.image score).max' (Finset.image_nonempty.2 Finset.univ_nonempty)
  let argmaxSet : Finset (Fin d) := Finset.univ.filter fun a ↦ score a = maxVal
  have hne : argmaxSet.Nonempty := by
    obtain ⟨a, _, ha⟩ := Finset.mem_image.1 (Finset.max'_mem (Finset.univ.image score) _)
    exact ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ a, ha⟩⟩
  exact argmaxSet.min' hne

/-- Optimality of `topCoordinatePCA d hd D` for any $d > 0$: its empirical second moment dominates
that of every coordinate $a \in \mathrm{Fin}\, d$. -/
theorem le_score_topCoordinatePCA {d : ℕ} (hd : 0 < d)
    (D : Multiset (EuclideanSpace ℝ (Fin d))) (a : Fin d) :
    (D.map fun z ↦ (z.ofLp a) ^ 2).sum ≤
      (D.map fun z ↦ (z.ofLp (topCoordinatePCA d hd D)) ^ 2).sum := by
  classical
  let score : Fin d → ℝ := fun a' ↦ (D.map fun z ↦ (z.ofLp a') ^ 2).sum
  let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let maxVal : ℝ :=
    (Finset.univ.image score).max' (Finset.image_nonempty.2 Finset.univ_nonempty)
  let argmaxSet : Finset (Fin d) := Finset.univ.filter fun a' ↦ score a' = maxVal
  have hne : argmaxSet.Nonempty := by
    obtain ⟨a₀, _, ha₀⟩ := Finset.mem_image.1 (Finset.max'_mem (Finset.univ.image score) _)
    exact ⟨a₀, Finset.mem_filter.2 ⟨Finset.mem_univ a₀, ha₀⟩⟩
  have hmem : argmaxSet.min' hne ∈ argmaxSet := Finset.min'_mem argmaxSet hne
  have htop_eq : topCoordinatePCA d hd D = argmaxSet.min' hne := rfl
  rw [htop_eq]
  change score a ≤ score (argmaxSet.min' hne)
  rw [(Finset.mem_filter.1 hmem).2]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem score (Finset.mem_univ a))

/-- **Proposition 4.5 (`\label{prop:coordinate-pca}`)**:
for $d = nq$ with $q \ge 2$ and $2m \le n$ ($m \ge 1$), there exist a distribution $\mathcal{P}_S$
over datasets of size $n$ in $\mathbb{R}^d$ and deletion requests $U_1, \dots, U_m$ of size $m$ such
that:
1. every sample in the support has size $n$ with `topCoordinatePCA d hd (sampleOf ω)` maximizing
   empirical second moment, and every deletion request $U_i(\omega) \le S(\omega)$ has size $m$;
2. every forget-only unlearning algorithm `(learn, unlearn)` over arbitrary measurable state space
   `W_mem` realizing `topCoordinatePCA d hd` and satisfying $(\alpha, \varepsilon)$-Rényi unlearning
   at size $n$ up to budget $m$ and empty-request utility $\eta$ obeys
   $$I(M; S) \ge m\Bigl(\log \frac{d}{n} - \beta_q \log\Bigl(\frac{d}{n} - 1\Bigr) -
   h(\beta_q)\Bigr);$$
3. the bare top-coordinate PCA output $M_{\mathrm{bare}} = \mathcal{A}_{\mathrm{PCA}}(S)$ obeys
   $I(M_{\mathrm{bare}}; S) = \log(d / n)$. -/
theorem topCoordinatePCA_memorization_lb {n m q : ℕ} (hm : 1 ≤ m) (hnm : 2 * m ≤ n)
    (hq : 2 ≤ q) {α ε η : ℝ} (hα : 1 < α) (hε : 0 ≤ ε) (hη0 : 0 ≤ η)
    {W_mem : Type*} [MeasurableSpace W_mem]
    (proj : W_mem → Fin (n * q)) (hproj : Measurable proj)
    (learn : Multiset (EuclideanSpace ℝ (Fin (n * q))) → Measure W_mem)
    [∀ D, IsProbabilityMeasure (learn D)]
    (htrain_proj : ∀ D : Multiset (EuclideanSpace ℝ (Fin (n * q))),
      (learn D).real (proj ⁻¹'
        {topCoordinatePCA (n * q) (Nat.mul_pos (by omega) (by omega)) D}) = 1)
    (unlearn : Multiset (EuclideanSpace ℝ (Fin (n * q))) → Kernel W_mem (Fin (n * q)))
    [∀ U, IsMarkovKernel (unlearn U)]
    (hru : IsStatefulRenyiUnlearningAtSize n m α ε learn unlearn)
    (hutil : ∀ m_mem : W_mem, (unlearn 0 m_mem).real {w' | w' ≠ proj m_mem} ≤ η) :
    let d := n * q
    let coord : (Fin n → Fin q) → Fin n → Fin d := fun ω j ↦
      ⟨j.val * q + (ω j).val, by dsimp [d]; nlinarith [j.isLt, (ω j).isLt]⟩
    let pt : (Fin n → Fin q) → Fin n → EuclideanSpace ℝ (Fin d) := fun ω j ↦
      Real.sqrt ((n - j.val : ℕ) : ℝ) • EuclideanSpace.single (coord ω j) 1
    let sampleOf : (Fin n → Fin q) → Multiset (EuclideanSpace ℝ (Fin d)) := fun ω ↦
      (Finset.univ : Finset (Fin n)).val.map (pt ω)
    let reqOf : Fin m → (Fin n → Fin q) → Multiset (EuclideanSpace ℝ (Fin d)) := fun i ω ↦
      ((Finset.univ.filter fun j : Fin n ↦
        j.val ≤ i.val ∨ n - (m - 1 - i.val) ≤ j.val).val).map (pt ω)
    let barBeta := min 1 (Real.exp (((α - 1) / α) * ε) * η ^ ((α - 1) / α))
    let βq := clippedRecoveryError q barBeta
    let P :=
      let _ : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
      sampleModelMeasure sampleOf learn
    (∀ ω : Fin n → Fin q, (sampleOf ω).card = n) ∧
    (∀ (i : Fin m) (ω : Fin n → Fin q), reqOf i ω ≤ sampleOf ω ∧ (reqOf i ω).card = m) ∧
    (∀ (ω : Fin n → Fin q) (a : Fin d),
      ((sampleOf ω).map fun z ↦ (z.ofLp a) ^ 2).sum ≤
        ((sampleOf ω).map fun z ↦
          (z.ofLp (topCoordinatePCA d (Nat.mul_pos (by omega) (by omega)) (sampleOf ω))) ^ 2).sum) ∧
    ((m : ℝ) * (Real.log ((d : ℝ) / (n : ℝ)) -
      βq * Real.log ((d : ℝ) / (n : ℝ) - 1) - Real.binEntropy βq) ≤
      (mutualInfoRV Prod.snd Prod.fst P).toReal) ∧
    ((mutualInfoRV (fun z ↦ topCoordinatePCA d (Nat.mul_pos (by omega) (by omega))
      (sampleOf z.1)) Prod.fst P).toReal = Real.log ((d : ℝ) / (n : ℝ))) := by
  intro d coord pt sampleOf reqOf barBeta βq P
  have hq_pos : 0 < q := by omega
  have hn_pos : 0 < n := by omega
  have hd_pos : 0 < d := by dsimp [d]; nlinarith
  let _ : Nonempty (Fin q) := ⟨⟨0, hq_pos⟩⟩
  have hratio : (d : ℝ) / (n : ℝ) = (q : ℝ) := by
    dsimp [d]; push_cast
    exact mul_div_cancel_left₀ (q : ℝ) (Nat.cast_ne_zero.mpr hn_pos.ne')
  have hcoord_inj : ∀ ω, Function.Injective (coord ω) := fun ω j₁ j₂ h ↦ by
    have hv := congrArg Fin.val h; dsimp only [coord] at hv; ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · nlinarith [(ω j₁).isLt]
    · nlinarith [(ω j₂).isLt]
  have hpt_inj : ∀ ω, Function.Injective (pt ω) := fun ω j₁ j₂ h ↦ by
    apply hcoord_inj ω
    have hev := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp (coord ω j₁)) h
    dsimp only [pt] at hev
    simp only [PiLp.smul_apply, PiLp.single_apply, ↓reduceIte, smul_eq_mul, mul_one] at hev
    by_contra hne
    rw [ite_eq_right hne, mul_zero] at hev
    have hpos : (0 : ℝ) < Real.sqrt ((n - j₁.val : ℕ) : ℝ) :=
      Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < n - j₁.val))
    linarith
  have hpca_subset : ∀ (ω : Fin n → Fin q) (I : Finset (Fin n)) (jstar : Fin n),
      jstar ∈ I → (∀ j ∈ I, jstar.val ≤ j.val) →
      topCoordinatePCA d hd_pos (I.val.map (pt ω)) = coord ω jstar := by
    intro ω I jstar hjstar hmin
    classical
    let _ : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
    dsimp only [topCoordinatePCA]
    let score : Fin d → ℝ := fun a ↦ ((I.val.map (pt ω)).map fun z ↦ (z.ofLp a) ^ 2).sum
    let maxVal : ℝ :=
      (Finset.univ.image score).max' (Finset.image_nonempty.2 Finset.univ_nonempty)
    let argmaxSet : Finset (Fin d) := Finset.univ.filter fun a ↦ score a = maxVal
    have hne : argmaxSet.Nonempty := by
      obtain ⟨a, _, ha⟩ := Finset.mem_image.1 (Finset.max'_mem (Finset.univ.image score) _)
      exact ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ a, ha⟩⟩
    have hscore : ∀ a : Fin d,
        score a =
          if h : ∃ j ∈ I, coord ω j = a then
            ((n - (Classical.choose h).val : ℕ) : ℝ)
          else 0 := by
      intro a
      dsimp only [score]
      rw [Multiset.map_map, Finset.sum_map_val]
      by_cases hex : ∃ j ∈ I, coord ω j = a
      · rw [dite_eq_left hex]
        obtain ⟨hjI, hca⟩ := Classical.choose_spec hex
        rw [Finset.sum_eq_single (Classical.choose hex)]
        · simp only [Function.comp_apply, pt, PiLp.smul_apply, PiLp.single_apply,
            hca, ↓reduceIte, smul_eq_mul, mul_one,
            Real.sq_sqrt (Nat.cast_nonneg (n - (Classical.choose hex).val))]
        · intro j hj hne
          have hne_c : a ≠ coord ω j := by
            intro h; rw [← hca] at h; exact hne (hcoord_inj ω h.symm)
          simp [pt, PiLp.single_apply, ite_eq_right hne_c]
        · intro hnot; exact absurd hjI hnot
      · rw [dite_eq_right hex]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hne_c : a ≠ coord ω j := fun h ↦ hex ⟨j, hj, h.symm⟩
        simp [pt, PiLp.single_apply, ite_eq_right hne_c]
    have hmax_eq : maxVal = ((n - jstar.val : ℕ) : ℝ) := by
      refine le_antisymm ?_ ?_
      · refine Finset.max'_le (Finset.univ.image score)
          (Finset.image_nonempty.2 Finset.univ_nonempty) ((n - jstar.val : ℕ) : ℝ) fun y hy ↦ ?_
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hy
        rw [hscore a]
        split_ifs with hex
        · obtain ⟨hjI, _⟩ := Classical.choose_spec hex
          have hle := hmin _ hjI
          exact_mod_cast (by omega : n - (Classical.choose hex).val ≤ n - jstar.val)
        · exact Nat.cast_nonneg _
      · refine Finset.le_max' (Finset.univ.image score) _
          (Finset.mem_image.2 ⟨coord ω jstar, Finset.mem_univ _, ?_⟩)
        rw [hscore (coord ω jstar), dite_eq_left ⟨jstar, hjstar, rfl⟩]
        have hch : Classical.choose (⟨jstar, hjstar, rfl⟩ : ∃ j ∈ I, coord ω j = coord ω jstar) =
            jstar :=
          hcoord_inj ω (Classical.choose_spec
            (⟨jstar, hjstar, rfl⟩ : ∃ j ∈ I, coord ω j = coord ω jstar)).2
        rw [hch]
    have hmem_argmax : coord ω jstar ∈ argmaxSet := by
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rw [hmax_eq, hscore (coord ω jstar), dite_eq_left ⟨jstar, hjstar, rfl⟩]
      have hch : Classical.choose (⟨jstar, hjstar, rfl⟩ : ∃ j ∈ I, coord ω j = coord ω jstar) =
          jstar :=
        hcoord_inj ω (Classical.choose_spec
          (⟨jstar, hjstar, rfl⟩ : ∃ j ∈ I, coord ω j = coord ω jstar)).2
      rw [hch]
    change argmaxSet.min' hne = coord ω jstar
    refine le_antisymm (Finset.min'_le argmaxSet (coord ω jstar) hmem_argmax)
      (Finset.le_min' argmaxSet hne (coord ω jstar) fun a ha ↦ ?_)
    have ha_eq := (Finset.mem_filter.1 ha).2
    rw [hmax_eq, hscore a] at ha_eq
    split_ifs at ha_eq with hex
    · obtain ⟨hjI, hca⟩ := Classical.choose_spec hex
      have hpos_jstar : 0 < n - jstar.val := by omega
      have hval_eq : n - (Classical.choose hex).val = n - jstar.val := by exact_mod_cast ha_eq
      have hj_eq : Classical.choose hex = jstar := by ext; omega
      rw [← hca, hj_eq]
    · have hpos_jstar : (0 : ℝ) < ((n - jstar.val : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < n - jstar.val)
      linarith
  have hcard : ∀ ω, (sampleOf ω).card = n := fun ω ↦ by simp [sampleOf]
  have hreq_le : ∀ i ω, reqOf i ω ≤ sampleOf ω := fun i ω ↦
    Multiset.map_le_map (Finset.val_le_iff.2 (Finset.subset_univ _))
  have hreq_card : ∀ i ω, (reqOf i ω).card = m := fun i ω ↦ by
    dsimp only [reqOf]
    rw [Multiset.card_map]
    let S₁ := Finset.univ.filter fun j : Fin n ↦ j.val ≤ i.val
    let S₂ := Finset.univ.filter fun j : Fin n ↦ n - (m - 1 - i.val) ≤ j.val
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter.2 fun j _ h1 h2 ↦ by omega
    have hunion : (Finset.univ.filter fun j : Fin n ↦
        j.val ≤ i.val ∨ n - (m - 1 - i.val) ≤ j.val) = S₁ ∪ S₂ := by
      ext j; simp [S₁, S₂]
    rw [hunion]
    change (S₁ ∪ S₂).card = m
    rw [Finset.card_union_of_disjoint hdisj]
    have hS₁ : S₁ = (Finset.range (i.val + 1)).attachFin
        (fun x hx ↦ by rw [Finset.mem_range] at hx; omega) := by
      ext j; simp [S₁]
    have hS₂ : S₂ = (Finset.Icc (n - (m - 1 - i.val)) (n - 1)).attachFin
        (fun x hx ↦ by rw [Finset.mem_Icc] at hx; omega) := by
      ext j; simp [S₂]; omega
    rw [hS₁, hS₂, Finset.card_attachFin, Finset.card_attachFin, Finset.card_range, Nat.card_Icc]
    omega
  have hW_full : ∀ ω, topCoordinatePCA d hd_pos (sampleOf ω) = coord ω ⟨0, hn_pos⟩ := fun ω ↦
    hpca_subset ω Finset.univ ⟨0, hn_pos⟩ (Finset.mem_univ _) (fun _ _ ↦ Nat.zero_le _)
  have hW_ret : ∀ (i : Fin m) (ω : Fin n → Fin q),
      topCoordinatePCA d hd_pos (retainedDataset (sampleOf ω) (reqOf i ω)) =
        coord ω ⟨i.val + 1, by omega⟩ := by
    intro i ω
    let I_req : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦
      j.val ≤ i.val ∨ n - (m - 1 - i.val) ≤ j.val
    let I_rem : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦
      ¬ (j.val ≤ i.val ∨ n - (m - 1 - i.val) ≤ j.val)
    have hret_eq : retainedDataset (sampleOf ω) (reqOf i ω) = I_rem.val.map (pt ω) := by
      have hpart : (Finset.univ : Finset (Fin n)).val = I_rem.val + I_req.val := by
        ext j
        rw [Multiset.count_add]
        have h1 : Multiset.count j (Finset.univ : Finset (Fin n)).val = 1 :=
          Multiset.count_eq_one_of_mem (Finset.univ : Finset (Fin n)).nodup (Finset.mem_univ j)
        by_cases hbad : j.val ≤ i.val ∨ n - (m - 1 - i.val) ≤ j.val
        · have h2 : Multiset.count j I_req.val = 1 :=
            Multiset.count_eq_one_of_mem I_req.nodup
              (Finset.mem_filter.2 ⟨Finset.mem_univ j, hbad⟩)
          have h3 : Multiset.count j I_rem.val = 0 := by
            rw [Multiset.count_eq_zero]
            simp only [I_rem, Finset.mem_val, Finset.mem_filter, Finset.mem_univ, true_and,
              not_not]
            exact hbad
          omega
        · have h2 : Multiset.count j I_req.val = 0 := by
            rw [Multiset.count_eq_zero]
            simp only [I_req, Finset.mem_val, Finset.mem_filter, Finset.mem_univ, true_and]
            exact hbad
          have h3 : Multiset.count j I_rem.val = 1 :=
            Multiset.count_eq_one_of_mem I_rem.nodup
              (Finset.mem_filter.2 ⟨Finset.mem_univ j, hbad⟩)
          omega
      rw [retainedDataset_eq_sub]
      dsimp only [sampleOf, reqOf]
      change (Finset.univ : Finset (Fin n)).val.map (pt ω) - I_req.val.map (pt ω) =
        I_rem.val.map (pt ω)
      rw [hpart, Multiset.map_add, add_tsub_cancel_right]
    rw [hret_eq]
    let jstar : Fin n := ⟨i.val + 1, by omega⟩
    have hjstar_val : jstar.val = i.val + 1 := rfl
    refine hpca_subset ω I_rem jstar ?_ ?_
    · dsimp only [I_rem]
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      omega
    · intro j hj
      dsimp only [I_rem] at hj
      have := (Finset.mem_filter.1 hj).2
      omega
  refine ⟨hcard, fun i ω ↦ ⟨hreq_le i ω, hreq_card i ω⟩,
    fun ω a ↦ le_score_topCoordinatePCA hd_pos (sampleOf ω) a, ?_, ?_⟩
  · let cand : ∀ i : Fin m,
        ((Fin i.val → Fin d) ×
          (Fin (i.val + 1) → {u : Multiset (EuclideanSpace ℝ (Fin d)) // ∃ k ω, reqOf k ω = u})) →
        Fin q → Fin d :=
      fun i _ c ↦ ⟨(i.val + 1) * q + c.val, by dsimp [d]; nlinarith [i.isLt, c.isLt]⟩
    have hlb := markov_conditional_support_lb_of_uniform hα hε sampleOf hcard
      (topCoordinatePCA d hd_pos) reqOf hreq_le (fun i ω ↦ (hreq_card i ω).le)
      proj hproj learn htrain_proj unlearn hru hη0 hutil
      (fun _ ↦ q) (fun _ ↦ by omega) cand
      (fun i ω ↦ ⟨ω ⟨i.val + 1, by omega⟩, by rw [hW_ret]⟩)
    have hent_step : ∀ i : Fin m,
        condEntropyRVReal (collapsedTargetVal sampleOf reqOf (topCoordinatePCA d hd_pos) i)
          (fun ω ↦ (strictPrefixTuple (Equiv.refl (Fin m))
              (fun k ↦ collapsedTargetVal sampleOf reqOf (topCoordinatePCA d hd_pos) k ω) i,
            inclusivePrefixTuple (Equiv.refl (Fin m))
              (fun k ↦ collapsedRequestVal reqOf k ω) i))
          (PMF.uniformFintype (Fin n → Fin q)).toMeasure = Real.log (q : ℝ) := by
      intro i
      let idx_i : Fin n := ⟨i.val + 1, by omega⟩
      let embed_i : Fin q → Fin d := fun c ↦
        ⟨(i.val + 1) * q + c.val, by dsimp [d]; nlinarith [i.isLt, c.isLt]⟩
      have hembed_inj : Function.Injective embed_i := fun c₁ c₂ h ↦ by
        have hv := congrArg Fin.val h; dsimp only [embed_i] at hv; ext; omega
      let embedFin_i : Fin q → CollapsedTarget sampleOf reqOf (topCoordinatePCA d hd_pos) :=
        fun c ↦ collapseTarget sampleOf reqOf (topCoordinatePCA d hd_pos) (embed_i c)
      have hembedFin_inj : Function.Injective embedFin_i :=
        collapseTarget_comp_injective sampleOf reqOf (topCoordinatePCA d hd_pos) hembed_inj fun c ↦
          ⟨i, fun j ↦ if j = idx_i then c else ⟨0, hq_pos⟩, by
            rw [hW_ret]
            simp [coord, embed_i, idx_i]⟩
      let reqSlice : ({j : Fin n // j ≠ idx_i} → Fin q) → Fin (i.val + 1) →
          Multiset (EuclideanSpace ℝ (Fin d)) :=
        fun ω_other k ↦
          ((Finset.univ.filter fun j : Fin n ↦
            j.val ≤ k.val ∨ n - (m - 1 - k.val) ≤ j.val).val).map fun j ↦
              if hj : j ≠ idx_i then
                let idx_j : {j : Fin n // j ≠ idx_i} := ⟨j, hj⟩
                Real.sqrt ((n - j.val : ℕ) : ℝ) •
                  EuclideanSpace.single ⟨j.val * q + (ω_other idx_j).val,
                    by dsimp [d]; nlinarith [j.isLt, (ω_other idx_j).isLt]⟩ 1
              else 0
      have hreqSlice_eq : ∀ (ω_other : {j : Fin n // j ≠ idx_i} → Fin q) (k : Fin (i.val + 1)),
          reqOf ⟨k.val, by omega⟩
            (fun j ↦ if hj : j ≠ idx_i then ω_other ⟨j, hj⟩ else ⟨0, hq_pos⟩) =
          reqSlice ω_other k := by
        intro ω_other k
        dsimp only [reqOf, reqSlice, pt, coord]
        refine Multiset.map_congr rfl fun j hj_mem ↦ ?_
        simp only [Finset.mem_val, Finset.mem_filter, Finset.mem_univ, true_and] at hj_mem
        have hj : j ≠ idx_i := by
          intro h; have := congrArg Fin.val h; dsimp [idx_i] at this; omega
        simp [hj]
      let g_i : ({j : Fin n // j ≠ idx_i} → Fin q) →
          ((Fin i.val → CollapsedTarget sampleOf reqOf (topCoordinatePCA d hd_pos)) ×
            (Fin (i.val + 1) → CollapsedRequest reqOf)) :=
        fun ω_other ↦
          (fun k : Fin i.val ↦
            let idx_k : {j : Fin n // j ≠ idx_i} := ⟨⟨k.val + 1, by omega⟩, by
              intro h; have := congrArg Fin.val h; dsimp [idx_i] at this; omega⟩
            collapseTarget sampleOf reqOf (topCoordinatePCA d hd_pos)
              ⟨(k.val + 1) * q + (ω_other idx_k).val,
                by dsimp [d]; nlinarith [k.isLt, i.isLt, (ω_other idx_k).isLt]⟩,
           fun k : Fin (i.val + 1) ↦
            CollapsedRequest.val (reqSlice ω_other k)
              ⟨⟨k.val, by omega⟩, fun j ↦ if hj : j ≠ idx_i then ω_other ⟨j, hj⟩ else ⟨0, hq_pos⟩,
                hreqSlice_eq ω_other k⟩)
      have hW_eq : collapsedTargetVal sampleOf reqOf (topCoordinatePCA d hd_pos) i =
          fun ω ↦ embedFin_i (ω idx_i) := by
        funext ω
        rw [← collapseTarget_target sampleOf reqOf (topCoordinatePCA d hd_pos) i ω, hW_ret]
      have hH_eq : (fun ω ↦ (strictPrefixTuple (Equiv.refl (Fin m))
              (fun k ↦ collapsedTargetVal sampleOf reqOf (topCoordinatePCA d hd_pos) k ω) i,
            inclusivePrefixTuple (Equiv.refl (Fin m))
              (fun k ↦ collapsedRequestVal reqOf k ω) i)) =
          fun ω ↦ g_i (fun j : {j : Fin n // j ≠ idx_i} ↦ ω j.1) := by
        funext ω
        ext1
        · ext k
          simp only [strictPrefixTuple_apply, Equiv.refl_apply, g_i]
          rw [← collapseTarget_target sampleOf reqOf (topCoordinatePCA d hd_pos), hW_ret]
        · ext k
          simp only [inclusivePrefixTuple_apply, Equiv.refl_apply, g_i]
          have hu_eq :
              reqOf ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.succ_le_of_lt i.isLt)⟩ ω =
              reqSlice (fun j : {j : Fin n // j ≠ idx_i} ↦ ω j.1) k := by
            dsimp only [reqOf, reqSlice, pt, coord]
            refine Multiset.map_congr rfl fun j hj_mem ↦ ?_
            simp only [Finset.mem_val, Finset.mem_filter, Finset.mem_univ, true_and] at hj_mem
            have hj : j ≠ idx_i := by
              intro h; have := congrArg Fin.val h; dsimp [idx_i] at this; omega
            simp [hj]
          have hcr : ∀ (u₁ u₂ : Multiset (EuclideanSpace ℝ (Fin d)))
              (h₁ : ∃ k' ω', reqOf k' ω' = u₁) (h₂ : ∃ k' ω', reqOf k' ω' = u₂),
              u₁ = u₂ → CollapsedRequest.val u₁ h₁ = CollapsedRequest.val u₂ h₂ :=
            fun _ _ _ _ h ↦ by subst h; rfl
          exact hcr _ _ _ _ hu_eq
      rw [hW_eq, hH_eq]
      exact condEntropyRVReal_uniform_coord_of_factor hq idx_i embedFin_i hembedFin_inj g_i
    simp_rw [hent_step, ite_eq_left hq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hlb
    rw [hratio]
    convert hlb using 2
    simp only [fanoPenalty_def, βq]; ring
  · rw [bare_mutualInfo_eq_shannonEntropy]
    let idx₀ : Fin n := ⟨0, hn_pos⟩
    let embed₀ : Fin q → Fin d := fun c ↦ ⟨0 * q + c.val, by dsimp [d]; nlinarith [c.isLt]⟩
    have hembed₀ : Function.Injective embed₀ := fun c₁ c₂ h ↦ by
      have hv := congrArg Fin.val h; dsimp only [embed₀] at hv; ext; omega
    have hW_eq : (fun ω ↦ topCoordinatePCA d hd_pos (sampleOf ω)) =
        fun ω ↦ embed₀ (ω idx₀) := by
      funext ω; rw [hW_full]
    rw [hW_eq, ← condEntropyRVReal_const_right (0 : Unit) Measurable.of_discrete.aemeasurable,
      hratio]
    exact condEntropyRVReal_uniform_coord_of_factor hq idx₀ embed₀ hembed₀ (fun _ ↦ ())

/-- **Bare deterministic-learner corollary of Proposition 4.5 (`\label{prop:coordinate-pca}`)**:
specialization of `topCoordinatePCA_memorization_lb` to `learn = deterministicLearner
(topCoordinatePCA (n * q) hd)`, `W_mem = Fin (n * q)`, and `proj = id`. -/
theorem topCoordinatePCA_memorization_lb_deterministic {n m q : ℕ} (hm : 1 ≤ m)
    (hnm : 2 * m ≤ n) (hq : 2 ≤ q) {α ε η : ℝ} (hα : 1 < α) (hε : 0 ≤ ε)
    (unlearn : Multiset (EuclideanSpace ℝ (Fin (n * q))) → Kernel (Fin (n * q)) (Fin (n * q)))
    [∀ U, IsMarkovKernel (unlearn U)]
    (hru : IsRenyiUnlearningAtSize n m α ε
      (deterministicLearner (topCoordinatePCA (n * q) (Nat.mul_pos (by omega) (by omega)))) unlearn)
    (hutil : HasDiscreteEmptyRequestUtility η unlearn) :
    let d := n * q
    let coord : (Fin n → Fin q) → Fin n → Fin d := fun ω j ↦
      ⟨j.val * q + (ω j).val, by dsimp [d]; nlinarith [j.isLt, (ω j).isLt]⟩
    let pt : (Fin n → Fin q) → Fin n → EuclideanSpace ℝ (Fin d) := fun ω j ↦
      Real.sqrt ((n - j.val : ℕ) : ℝ) • EuclideanSpace.single (coord ω j) 1
    let sampleOf : (Fin n → Fin q) → Multiset (EuclideanSpace ℝ (Fin d)) := fun ω ↦
      (Finset.univ : Finset (Fin n)).val.map (pt ω)
    let reqOf : Fin m → (Fin n → Fin q) → Multiset (EuclideanSpace ℝ (Fin d)) := fun i ω ↦
      ((Finset.univ.filter fun j : Fin n ↦
        j.val ≤ i.val ∨ n - (m - 1 - i.val) ≤ j.val).val).map (pt ω)
    let barBeta := min 1 (Real.exp (((α - 1) / α) * ε) * η ^ ((α - 1) / α))
    let βq := clippedRecoveryError q barBeta
    let P :=
      let _ : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
      sampleModelMeasure sampleOf
        (deterministicLearner (topCoordinatePCA d (Nat.mul_pos (by omega) (by omega))))
    (∀ ω : Fin n → Fin q, (sampleOf ω).card = n) ∧
    (∀ (i : Fin m) (ω : Fin n → Fin q), reqOf i ω ≤ sampleOf ω ∧ (reqOf i ω).card = m) ∧
    (∀ (ω : Fin n → Fin q) (a : Fin d),
      ((sampleOf ω).map fun z ↦ (z.ofLp a) ^ 2).sum ≤
        ((sampleOf ω).map fun z ↦
          (z.ofLp (topCoordinatePCA d (Nat.mul_pos (by omega) (by omega)) (sampleOf ω))) ^ 2).sum) ∧
    ((m : ℝ) * (Real.log ((d : ℝ) / (n : ℝ)) -
      βq * Real.log ((d : ℝ) / (n : ℝ) - 1) - Real.binEntropy βq) ≤
      (mutualInfoRV Prod.snd Prod.fst P).toReal) ∧
    ((mutualInfoRV (fun z ↦ topCoordinatePCA d (Nat.mul_pos (by omega) (by omega))
      (sampleOf z.1)) Prod.fst P).toReal = Real.log ((d : ℝ) / (n : ℝ))) := by
  rw [hasDiscreteEmptyRequestUtility_iff] at hutil
  exact topCoordinatePCA_memorization_lb hm hnm hq hα hε hutil.1
    id measurable_id
    (deterministicLearner (topCoordinatePCA (n * q) (Nat.mul_pos (by omega) (by omega))))
    (fun D ↦ by
      rw [deterministicLearner_apply, Measure.real, Set.preimage_id,
        Measure.dirac_apply' _ (measurableSet_singleton _),
          Set.indicator_of_mem (Set.mem_singleton _),
        Pi.one_apply, ENNReal.toReal_one])
    unlearn (isStatefulRenyiUnlearningAtSize_iff.2 fun S hS U hUS hUm ↦
      isRenyiUnlearningAtSize_iff.1 hru S hS U hUS hUm)
    (fun w ↦ hutil.2.2 w)

end TopCoordinatePCA

end Papers.arxiv_2610_10519
