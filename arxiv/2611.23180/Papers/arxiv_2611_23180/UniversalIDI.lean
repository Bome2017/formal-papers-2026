module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blachar, Jonathan Hermon, Justin Salez,
   "Cutoff on abelian groups", arXiv:2611.23180, https://arxiv.org/abs/2611.23180. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_23180.PoissonPoincare

import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Universal Information-Theoretic Differential Inequality for Abelian Random Walks

This module formalizes the projection of the tensorized Poisson weighted Poincaré inequality onto
finite abelian groups (`Proposition 3`, `\label{pr:proj}`) and deduces the universal
information-theoretic differential inequality (IDI) (`Theorem 3`, `\label{th:IDI}`) for the
continuous-time abelian random walk $(X_t)_{t \ge 0}$.

## Main declarations

* `ProbabilityTheory.muStar`: minimum nonzero jump probability
  $\mu_\star = \min\{\mu(s) : s \in \mathrm{supp}(\mu)\}$.
* `ProbabilityTheory.psiIDI`: the universal IDI rate
  $\Psi(t) = 550 t \max(1, \log(1 / (\mu_\star t)))$.
* `ProbabilityTheory.abelianWalkPoissLaw`: the law $\mu_t = \mathrm{law}(X_t)$ of the
  continuous-time abelian random walk with jump distribution $\mu$ at time $t \ge 0$, realized as
  the pushforward of independent Poisson jump counts on $\mathrm{supp}(\mu)$.
* `ProbabilityTheory.shannonEntropy`, `ProbabilityTheory.varentropy`: Shannon entropy $\mathrm{Ent}$
  and varentropy $\mathrm{Varent}$ of a probability measure on a finite group.
* `ProbabilityTheory.abelianWalk_local_poincare`: local weighted Poincaré inequality for $\mu_t$
  (`Proposition 3`, `\label{pr:proj}`).
* `ProbabilityTheory.abelianWalkPoissLaw_hasDerivAt`: Kolmogorov forward / Fokker–Planck equation
  $\frac{\mathrm{d}}{\mathrm{d}t}\mu_t = \mathcal{L}^\top \mu_t$.
* `ProbabilityTheory.abelianWalk_entropy_hasDerivAt`: derivative formula for $\mathrm{Ent}(X_t)$.
* `ProbabilityTheory.abelianWalk_universal_idi`: universal IDI
  $\mathrm{Varent}(X_t) \le \Psi(t) \frac{\mathrm{d}}{\mathrm{d}t}\mathrm{Ent}(X_t)$
  (`Theorem 3`, `\label{th:IDI}`).

## Source correspondence

* `draft.tex` (`arXiv:2611.23180v1`):
  * Definition of $\mu_\star$ (`\label{assume:sparse}` / Sec. 1.1): `ProbabilityTheory.muStar`,
    `ProbabilityTheory.card_supp_le_inv_muStar`.
  * Definitions of $\mathrm{Ent}$ and $\mathrm{Varent}$ (Sec. 2.1):
    `ProbabilityTheory.shannonEntropy`, `ProbabilityTheory.varentropy`.
  * Definition of $\Psi(t)$ (`\label{def:psi}`): `ProbabilityTheory.psiIDI`.
  * Proposition 3 (`\label{pr:proj}`): `ProbabilityTheory.abelianWalk_local_poincare`.
  * Fokker–Planck equation and Theorem 3 (`\label{th:IDI}`):
    `ProbabilityTheory.abelianWalkPoissLaw_hasDerivAt`,
    `ProbabilityTheory.abelianWalk_entropy_hasDerivAt`,
    `ProbabilityTheory.abelianWalk_universal_idi`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real
open scoped NNReal ENNReal BigOperators

open ProbabilityTheory

namespace Papers.arxiv_2611_23180

section RateAndSupport

variable {G : Type*} [Fintype G] [MeasurableSpace G]

/-- The support of a finite measure on a finite space, as a `Finset`. -/
def measureSupport (μ : Measure G) : Finset G :=
  @Finset.filter G (fun s : G ↦ 0 < μ.real {s}) (Classical.decPred _) Finset.univ

/-- Definitional expansion of `ProbabilityTheory.measureSupport`. -/
lemma measureSupport_def (μ : Measure G) :
    measureSupport μ =
      @Finset.filter G (fun s : G ↦ 0 < μ.real {s}) (Classical.decPred _) Finset.univ := rfl

@[simp]
lemma mem_measureSupport {μ : Measure G} {s : G} :
    s ∈ measureSupport μ ↔ 0 < μ.real {s} := by
  simp [measureSupport_def]

lemma measureSupport_nonempty [MeasurableSingletonClass G] (μ : Measure G)
    [IsProbabilityMeasure μ] : (measureSupport μ).Nonempty := by
  by_contra h_empty
  rw [Finset.not_nonempty_iff_eq_empty] at h_empty
  have hzero : ∀ s : G, μ.real {s} = 0 := fun s ↦ by
    have hnot : s ∉ measureSupport μ := by simp [h_empty]
    rw [mem_measureSupport] at hnot
    exact le_antisymm (not_lt.mp hnot) measureReal_nonneg
  have huniv : (⋃ a : G, ({a} : Set G)) = Set.univ := by ext x; simp
  have hsum : ∑ s : G, μ.real {s} = 1 := by
    rw [← measureReal_biUnion_finset (fun a _ b _ hab ↦ by simp [hab])
      (fun a _ ↦ measurableSet_singleton a)]
    simp [huniv]
  simp [hzero] at hsum

/-- Minimum nonzero jump probability $\mu_\star = \min\{\mu(s) : s \in \mathrm{supp}(\mu)\}$. -/
def muStar (μ : Measure G) : ℝ :=
  if h : (measureSupport μ).Nonempty then
    (measureSupport μ).inf' h fun s ↦ μ.real {s}
  else 0

/-- Definitional expansion of `ProbabilityTheory.muStar`. -/
lemma muStar_def (μ : Measure G) :
    muStar μ =
      if h : (measureSupport μ).Nonempty then
        (measureSupport μ).inf' h fun s ↦ μ.real {s}
      else 0 := rfl

lemma muStar_pos [MeasurableSingletonClass G] (μ : Measure G) [IsProbabilityMeasure μ] :
    0 < muStar μ := by
  rw [muStar_def]
  split_ifs with h
  · rw [Finset.lt_inf'_iff]
    intro s hs
    exact mem_measureSupport.mp hs
  · exact False.elim (h (measureSupport_nonempty μ))

lemma muStar_le [MeasurableSingletonClass G] {μ : Measure G} [IsProbabilityMeasure μ] {s : G}
    (hs : 0 < μ.real {s}) : muStar μ ≤ μ.real {s} := by
  rw [muStar_def]
  split_ifs with h
  · exact Finset.inf'_le _ (mem_measureSupport.mpr hs)
  · exact False.elim (h (measureSupport_nonempty μ))

lemma muStar_le_one [MeasurableSingletonClass G] (μ : Measure G) [IsProbabilityMeasure μ] :
    muStar μ ≤ 1 := by
  obtain ⟨s, hs⟩ := measureSupport_nonempty μ
  exact (muStar_le (mem_measureSupport.mp hs)).trans (measureReal_mono (Set.subset_univ _) |>.trans
    (by simp))

/-- Equation (351): $|\mathrm{supp}(\mu)| \le 1 / \mu_\star$. -/
theorem card_supp_le_inv_muStar [MeasurableSingletonClass G] (μ : Measure G)
    [IsProbabilityMeasure μ] :
    ((measureSupport μ).card : ℝ) ≤ (muStar μ)⁻¹ := by
  have hpos := muStar_pos μ
  have huniv : (⋃ a : G, ({a} : Set G)) = Set.univ := by ext x; simp
  rw [← one_div, le_div_iff₀ hpos]
  calc (measureSupport μ).card * muStar μ
      = ∑ _s ∈ measureSupport μ, muStar μ := by simp
    _ ≤ ∑ s ∈ measureSupport μ, μ.real {s} :=
        Finset.sum_le_sum fun s hs ↦ muStar_le (mem_measureSupport.mp hs)
    _ ≤ ∑ s : G, μ.real {s} :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ measureReal_nonneg
    _ = 1 := by
        rw [← measureReal_biUnion_finset (fun a _ b _ hab ↦ by simp [hab])
          (fun a _ ↦ measurableSet_singleton a)]
        simp [huniv]

/-- Universal IDI rate function $\Psi(t) = 550 \, t \max\{1, \log(1 / (\mu_\star t))\}$
(`\label{def:psi}`). -/
def psiIDI (μ : Measure G) (t : ℝ) : ℝ :=
  550 * t * max 1 (Real.log (1 / (muStar μ * t)))

lemma psiIDI_def (μ : Measure G) (t : ℝ) :
    psiIDI μ t = 550 * t * max 1 (Real.log (1 / (muStar μ * t))) := rfl

lemma psiIDI_pos (μ : Measure G) {t : ℝ} (ht : 0 < t) : 0 < psiIDI μ t := by
  rw [psiIDI_def]
  exact mul_pos (by positivity) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))

lemma psiPoincare_le_mul_psiIDI [MeasurableSingletonClass G] {μ : Measure G}
    [IsProbabilityMeasure μ] {t : ℝ} (ht : 0 < t) {s : G} (hs : 0 < μ.real {s}) :
    psiPoincare (t * μ.real {s}) ≤ μ.real {s} * psiIDI μ t := by
  have hμstar : 0 < muStar μ := muStar_pos μ
  have hle : muStar μ ≤ μ.real {s} := muStar_le hs
  have hlog : Real.log (1 / (t * μ.real {s})) ≤ Real.log (1 / (muStar μ * t)) := by
    refine Real.log_le_log (by positivity) ?_
    refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
    nlinarith
  rw [psiPoincare_def, psiIDI_def]
  have hmax : max 1 (Real.log (1 / (t * μ.real {s}))) ≤
      max 1 (Real.log (1 / (muStar μ * t))) := max_le_max le_rfl hlog
  calc 550 * (t * μ.real {s}) * max 1 (Real.log (1 / (t * μ.real {s})))
      = μ.real {s} * (550 * t * max 1 (Real.log (1 / (t * μ.real {s})))) := by ring
    _ ≤ μ.real {s} * (550 * t * max 1 (Real.log (1 / (muStar μ * t)))) := by
        refine mul_le_mul_of_nonneg_left ?_ hs.le
        exact mul_le_mul_of_nonneg_left hmax (by positivity)

/-- Monotonicity of $t \mapsto \Psi(t)$ on $(0, \infty)$. -/
lemma monotoneOn_psiIDI [MeasurableSingletonClass G] (μ : Measure G) [IsProbabilityMeasure μ] :
    MonotoneOn (psiIDI μ) (Set.Ioi 0) := by
  intro a ha b hb hab
  have ha0 : 0 < a := ha
  have hb0 : 0 < b := hb
  have hm := muStar_pos μ
  simp only [psiIDI_def]
  rcases le_total (Real.log (1 / (muStar μ * b))) 1 with hb1 | hb1
  · rw [max_eq_left hb1]
    rcases le_total (Real.log (1 / (muStar μ * a))) 1 with ha1 | ha1
    · rw [max_eq_left ha1]
      nlinarith
    · rw [max_eq_right ha1]
      have ha_le : muStar μ * a ≤ Real.exp (-1) := by
        rw [Real.le_log_iff_exp_le (by positivity), one_div,
          le_inv_comm₀ (Real.exp_pos 1) (by positivity), ← Real.exp_neg] at ha1
        exact ha1
      -- On `(0, 1/(μ_* e)]`, `t ↦ t * log(1/(μ_* t))` is increasing and bounded by `b`.
      have h_conc : a * Real.log (1 / (muStar μ * a)) ≤ (Real.exp (-1) / muStar μ) * 1 := by
        have h_diff : Real.log (Real.exp (-1) / (muStar μ * a)) ≤
            Real.exp (-1) / (muStar μ * a) - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        have h_eq : Real.log (1 / (muStar μ * a)) =
            1 + Real.log (Real.exp (-1) / (muStar μ * a)) := by
          rw [Real.log_div (Real.exp_pos (-1)).ne' (by positivity), Real.log_exp,
            Real.log_div one_ne_zero (by positivity), Real.log_one]
          ring
        have h1 : muStar μ * a * (1 + (Real.exp (-1) / (muStar μ * a) - 1)) = Real.exp (-1) := by
          field_simp [hm.ne', ha0.ne']
          ring
        have h2 : muStar μ * a * Real.log (1 / (muStar μ * a)) ≤ Real.exp (-1) := by
          calc muStar μ * a * Real.log (1 / (muStar μ * a))
              = muStar μ * a * (1 + Real.log (Real.exp (-1) / (muStar μ * a))) := by rw [h_eq]
            _ ≤ muStar μ * a * (1 + (Real.exp (-1) / (muStar μ * a) - 1)) := by
                refine mul_le_mul_of_nonneg_left (add_le_add_right h_diff 1) (by positivity)
            _ = Real.exp (-1) := h1
        rw [mul_one, le_div_iff₀ hm]
        linarith
      have hb_ge : Real.exp (-1) ≤ muStar μ * b := by
        rw [Real.log_le_iff_le_exp (by positivity), one_div,
          inv_le_comm₀ (by positivity) (Real.exp_pos 1), ← Real.exp_neg] at hb1
        exact hb1
      have hb_ge' : Real.exp (-1) / muStar μ ≤ b := (div_le_iff₀ hm).mpr (by linarith)
      nlinarith
  · rw [max_eq_right hb1]
    have ha1 : 1 ≤ Real.log (1 / (muStar μ * a)) := by
      refine hb1.trans (Real.log_le_log (by positivity) ?_)
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
    rw [max_eq_right ha1]
    have h_diff : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have h_eq : Real.log (1 / (muStar μ * a)) =
        Real.log (1 / (muStar μ * b)) + Real.log (b / a) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1
      field_simp [hm.ne', ha0.ne', hb0.ne']
    have h_prod : a * Real.log (1 / (muStar μ * a)) ≤ b * Real.log (1 / (muStar μ * b)) := by
      calc a * Real.log (1 / (muStar μ * a))
          = a * (Real.log (1 / (muStar μ * b)) + Real.log (b / a)) := by rw [h_eq]
        _ ≤ a * (Real.log (1 / (muStar μ * b)) + (b / a - 1)) := by
            refine mul_le_mul_of_nonneg_left (add_le_add_right h_diff _) ha0.le
        _ = a * Real.log (1 / (muStar μ * b)) + (b - a) := by field_simp [ha0.ne']
        _ ≤ a * Real.log (1 / (muStar μ * b)) + (b - a) * Real.log (1 / (muStar μ * b)) := by
            refine add_le_add_right ?_ _
            exact le_mul_of_one_le_right (by linarith) hb1
        _ = b * Real.log (1 / (muStar μ * b)) := by ring
    nlinarith

end RateAndSupport

section Entropy

/-- Shannon entropy $\mathrm{Ent}(\nu) = \sum_{g \in G} \nu(g) \log \frac{1}{\nu(g)}$. -/
def shannonEntropy {G : Type*} [Fintype G] [MeasurableSpace G] (ν : Measure G) : ℝ :=
  ∑ g : G, - (ν.real {g}) * Real.log (ν.real {g})

/-- Definitional expansion of `ProbabilityTheory.shannonEntropy`. -/
lemma shannonEntropy_def {G : Type*} [Fintype G] [MeasurableSpace G] (ν : Measure G) :
    shannonEntropy ν = ∑ g : G, - (ν.real {g}) * Real.log (ν.real {g}) := rfl

/-- Varentropy $\mathrm{Varent}(\nu) = \mathrm{Var}_\nu\bigl(\log \frac{1}{\nu}\bigr)$. -/
def varentropy {G : Type*} [MeasurableSpace G] (ν : Measure G) : ℝ :=
  Var[fun g : G ↦ - Real.log (ν.real {g}); ν]

/-- Definitional expansion of `ProbabilityTheory.varentropy`. -/
lemma varentropy_def {G : Type*} [MeasurableSpace G] (ν : Measure G) :
    varentropy ν = Var[fun g : G ↦ - Real.log (ν.real {g}); ν] := rfl

end Entropy

section AbelianWalk

variable {G : Type*} [AddCommGroup G] [Fintype G] [MeasurableSpace G]

/-- The law $\mu_t = \mathrm{law}(X_t)$ of the continuous-time abelian random walk on $G$ with jump
distribution $\mu$, realized as the pushforward of independent $\mathrm{Pois}(t \mu(s))$ jump counts
over $s \in \mathrm{supp}(\mu)$ under $(x_s) \mapsto \sum_s x_s s$. -/
def abelianWalkPoissLaw (μ : Measure G) (t : ℝ) : Measure G :=
  let S := measureSupport μ
  let e := S.equivFin.symm
  (Measure.pi fun i : Fin S.card ↦ poissonMeasure (t * μ.real {(e i).1}).toNNReal).map
    (fun x : Fin S.card → ℕ ↦ ∑ i : Fin S.card, x i • (e i).1)

/-- Definitional expansion of `ProbabilityTheory.abelianWalkPoissLaw`. -/
lemma abelianWalkPoissLaw_def (μ : Measure G) (t : ℝ) :
    abelianWalkPoissLaw μ t =
      let S := measureSupport μ
      let e := S.equivFin.symm
      (Measure.pi fun i : Fin S.card ↦ poissonMeasure (t * μ.real {(e i).1}).toNNReal).map
        (fun x : Fin S.card → ℕ ↦ ∑ i : Fin S.card, x i • (e i).1) := rfl

instance abelianWalkPoissLaw_isProbabilityMeasure (μ : Measure G) (t : ℝ) :
    IsProbabilityMeasure (abelianWalkPoissLaw μ t) := by
  rw [abelianWalkPoissLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).2
    inferInstance

variable [MeasurableSingletonClass G]

private lemma measureReal_iUnion_of_pairwise {α ι : Type*} [MeasurableSpace α] [Countable ι]
    {m : Measure α} [IsFiniteMeasure m] {s : ι → Set α}
    (hd : Pairwise fun i j ↦ Disjoint (s i) (s j))
    (hm : ∀ i, MeasurableSet (s i)) :
    m.real (⋃ i, s i) = ∑' i, m.real (s i) := by
  simp only [measureReal_def, measure_iUnion hd hm,
    ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top _ _)]

private lemma real_tsum_fiberwise_of_nonneg {α β : Type*} [Fintype β]
    {f : α → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hf : Summable f) (ρ : α → β) :
    (∑' x, f x) = ∑ b : β, ∑' x : {x : α // ρ x = b}, f x.1 := by
  have h1 := (tsum_fiberwise (fun x ↦ ENNReal.ofReal (f x)) ρ).symm
  rw [← ENNReal.toReal_ofReal (tsum_nonneg hf0), ENNReal.ofReal_tsum_of_nonneg hf0 hf, h1,
    tsum_fintype, ENNReal.toReal_sum (fun b _ ↦ ne_of_lt (lt_of_le_of_lt
      (tsum_comp_le_tsum_of_injective Subtype.val_injective (fun x ↦ ENNReal.ofReal (f x)))
      (by rw [← ENNReal.ofReal_tsum_of_nonneg hf0 hf]; exact ENNReal.ofReal_lt_top)))]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have h_eq : (∑' x : ρ ⁻¹' {b}, ENNReal.ofReal (f x.1)) =
      ENNReal.ofReal (∑' x : {x : α // ρ x = b}, f x.1) :=
    (ENNReal.ofReal_tsum_of_nonneg (fun x : {x : α // ρ x = b} ↦ hf0 x.1) (hf.subtype _)).symm
  rw [h_eq]
  exact ENNReal.toReal_ofReal (tsum_nonneg fun x : {x : α // ρ x = b} ↦ hf0 x.1)

private lemma abelianWalkPoissLaw_real_singleton_pos_iff_submonoid {μ : Measure G} {t : ℝ}
    (ht : 0 < t) {g : G} :
    0 < (abelianWalkPoissLaw μ t).real {g} ↔
      ∃ x : Fin (measureSupport μ).card → ℕ,
        (∑ i, x i • ((measureSupport μ).equivFin.symm i).1) = g := by
  let S := measureSupport μ
  let e := S.equivFin.symm
  let ρ : (Fin S.card → ℕ) → G := fun x ↦ ∑ i, x i • (e i).1
  let πi : Fin S.card → Measure ℕ := fun i ↦ poissonMeasure (t * μ.real {(e i).1}).toNNReal
  let πm : Measure (Fin S.card → ℕ) := Measure.pi πi
  have h_rate_pos : ∀ i : Fin S.card, 0 < (t * μ.real {(e i).1}).toNNReal := fun i ↦
    Real.toNNReal_pos.mpr (mul_pos ht (mem_measureSupport.mp (e i).2))
  have hπ_pos : ∀ x : Fin S.card → ℕ, 0 < πm.real {x} := fun x ↦ by
    have huniv : ({x} : Set (Fin S.card → ℕ)) = Set.pi Set.univ fun i ↦ ({x i} : Set ℕ) := by
      ext y; simp [funext_iff]
    rw [measureReal_def, show πm = Measure.pi πi from rfl, huniv, Measure.pi_pi,
      ENNReal.toReal_prod]
    exact Finset.prod_pos fun i _ ↦ by
      change 0 < (πi i).real {x i}
      exact poissonMeasure_real_singleton_pos (x i) (h_rate_pos i)
  have h_map : (abelianWalkPoissLaw μ t).real {g} = πm.real (ρ ⁻¹' {g}) := by
    change ((Measure.pi πi).map ρ).real {g} = πm.real (ρ ⁻¹' {g})
    rw [measureReal_def, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton g),
      ← measureReal_def]
  rw [h_map]
  constructor
  · intro hpos
    by_contra h_empty
    push Not at h_empty
    have hpre : ρ ⁻¹' {g} = ∅ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      exact h_empty x
    simp [hpre] at hpos
  · rintro ⟨x, hx⟩
    have hx_mem : {x} ⊆ ρ ⁻¹' {g} := by
      intro y hy
      simp only [Set.mem_singleton_iff] at hy
      subst hy
      exact hx
    exact lt_of_lt_of_le (hπ_pos x) (measureReal_mono hx_mem)

private lemma abelianWalkPoissLaw_real_singleton_pos_add_iff {μ : Measure G} {t : ℝ} (ht : 0 < t)
    {g s : G} (hs : s ∈ measureSupport μ) :
    0 < (abelianWalkPoissLaw μ t).real {g + s} ↔ 0 < (abelianWalkPoissLaw μ t).real {g} := by
  let S := measureSupport μ
  let e := S.equivFin.symm
  let i0 : Fin S.card := S.equivFin ⟨s, hs⟩
  have hi0 : (e i0).1 = s := by simp [e, i0]
  rw [abelianWalkPoissLaw_real_singleton_pos_iff_submonoid ht,
    abelianWalkPoissLaw_real_singleton_pos_iff_submonoid ht]
  constructor
  · rintro ⟨x, hx⟩
    have h_ord : 0 < addOrderOf s := IsOfFinAddOrder.addOrderOf_pos (isOfFinAddOrder_of_finite s)
    refine ⟨x + Pi.single (M := fun _ ↦ ℕ) i0 (addOrderOf s - 1), ?_⟩
    have h_sum : ∑ i, (x + Pi.single (M := fun _ ↦ ℕ) i0 (addOrderOf s - 1)) i • (e i).1 =
        (∑ i, x i • (e i).1) + (addOrderOf s - 1) • s := by
      simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single i0 (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
        (fun h ↦ False.elim (h (Finset.mem_univ _)))]
      simp [hi0]
    rw [h_sum, hx]
    have h_nsmul : (addOrderOf s - 1) • s + s = addOrderOf s • s := by
      rw [← succ_nsmul, Nat.sub_add_cancel h_ord]
    calc g + s + (addOrderOf s - 1) • s
        = g + ((addOrderOf s - 1) • s + s) := by abel
      _ = g + addOrderOf s • s := by rw [h_nsmul]
      _ = g + 0 := by rw [addOrderOf_nsmul_eq_zero]
      _ = g := add_zero g
  · rintro ⟨x, hx⟩
    refine ⟨x + Pi.single (M := fun _ ↦ ℕ) i0 1, ?_⟩
    have h_sum : ∑ i, (x + Pi.single (M := fun _ ↦ ℕ) i0 1) i • (e i).1 =
        (∑ i, x i • (e i).1) + (1 : ℕ) • s := by
      simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single i0 (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
        (fun h ↦ False.elim (h (Finset.mem_univ _)))]
      simp [hi0]
    simpa [S, e, one_nsmul, hx] using h_sum

/-- **Proposition 3 (`\label{pr:proj}`): Local weighted Poincaré inequality for the abelian
random walk law $\mu_t$.** -/
theorem abelianWalk_local_poincare (μ : Measure G) [IsProbabilityMeasure μ]
    {t : ℝ} (ht : 0 < t) (f : G → ℝ) :
    Var[f; abelianWalkPoissLaw μ t] ≤
      psiIDI μ t * ∑ g : G, ∑ s : G,
        μ.real {s} *
          phiWeight ((abelianWalkPoissLaw μ t).real {g}) ((abelianWalkPoissLaw μ t).real {g + s}) *
          (f (g + s) - f g) ^ 2 := by
  let S := measureSupport μ
  let e := S.equivFin.symm
  let ρ : (Fin S.card → ℕ) → G := fun x ↦ ∑ i : Fin S.card, x i • (e i).1
  let r : Fin S.card → ℝ := fun i ↦ t * μ.real {(e i).1}
  let πi : Fin S.card → Measure ℕ := fun i ↦ poissonMeasure (r i).toNNReal
  let πm : Measure (Fin S.card → ℕ) := Measure.pi πi
  have hr_pos : ∀ i, 0 < r i := fun i ↦ mul_pos ht (mem_measureSupport.mp (e i).2)
  have hf_meas : Measurable f := measurable_of_countable f
  have hρ_meas : Measurable ρ := measurable_of_countable ρ
  have hvar : Var[f; abelianWalkPoissLaw μ t] = Var[f ∘ ρ; πm] := by
    change Var[f; πm.map ρ] = Var[f ∘ ρ; πm]
    exact variance_map hf_meas.aemeasurable hρ_meas.aemeasurable
  let C : ℝ := Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ (fun g : G ↦ |f g|)
  have hbound : ∀ x : Fin S.card → ℕ, |f (ρ x)| ≤ C := fun x ↦
    Finset.le_sup' (fun g : G ↦ |f g|) (Finset.mem_univ (ρ x))
  have htensor := poisson_tensor_poincare_real_of_bounded hr_pos hbound
  change Var[f ∘ ρ; πm] ≤ _ at htensor
  have hπ_sum : Summable fun x : Fin S.card → ℕ ↦ πm.real {x} := by
    refine summable_of_sum_le (c := 1) (fun _ ↦ measureReal_nonneg) fun s ↦ ?_
    have hunion : ∑ x ∈ s, πm.real {x} = πm.real (⋃ x ∈ s, {x}) := by
      rw [measureReal_biUnion_finset (fun x _ y _ hxy ↦ by simp [hxy])
        (fun x _ ↦ measurableSet_singleton x)]
    rw [hunion]
    exact measureReal_mono (Set.subset_univ _) |>.trans (by simp)
  have h_fiber_proj : ∀ (i : Fin S.card),
      (∑' x : Fin S.card → ℕ, phiWeight (πm.real {x}) (πm.real {x + Pi.single i 1}) *
          ((f ∘ ρ) (x + Pi.single i 1) - (f ∘ ρ) x) ^ 2) ≤
        ∑ g : G, phiWeight ((abelianWalkPoissLaw μ t).real {g})
            ((abelianWalkPoissLaw μ t).real {g + (e i).1}) * (f (g + (e i).1) - f g) ^ 2 := by
    intro i
    have h_inj : Function.Injective (fun x : Fin S.card → ℕ ↦ x + Pi.single i 1) := by
      intro x y hxy
      ext j
      have hj := congrFun hxy j
      dsimp at hj
      omega
    have hπ_shift : Summable fun x : Fin S.card → ℕ ↦ πm.real {x + Pi.single i 1} :=
      hπ_sum.comp_injective h_inj
    have h_wt_sum : Summable fun x : Fin S.card → ℕ ↦
        phiWeight (πm.real {x}) (πm.real {x + Pi.single i 1}) :=
      summable_phiWeight hπ_sum hπ_shift (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_nonneg)
    have h_term_sum : Summable fun x : Fin S.card → ℕ ↦
        phiWeight (πm.real {x}) (πm.real {x + Pi.single i 1}) *
          ((f ∘ ρ) (x + Pi.single i 1) - (f ∘ ρ) x) ^ 2 := by
      refine Summable.of_nonneg_of_le (fun x ↦ mul_nonneg
          (phiWeight_nonneg measureReal_nonneg measureReal_nonneg) (sq_nonneg _)) (fun x ↦ ?_)
        (h_wt_sum.mul_right ((2 * C) ^ 2))
      refine mul_le_mul_of_nonneg_left ?_ (phiWeight_nonneg measureReal_nonneg measureReal_nonneg)
      have habs : |(f ∘ ρ) (x + Pi.single i 1) - (f ∘ ρ) x| ≤ 2 * C := by
        calc |(f ∘ ρ) (x + Pi.single i 1) - (f ∘ ρ) x|
            ≤ |(f ∘ ρ) (x + Pi.single i 1)| + |(f ∘ ρ) x| := abs_sub _ _
          _ ≤ C + C := add_le_add (hbound _) (hbound _)
          _ = 2 * C := by ring
      rw [← sq_abs ((f ∘ ρ) (x + Pi.single i 1) - (f ∘ ρ) x)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have h_rho_step : ∀ x : Fin S.card → ℕ, ρ (x + Pi.single i 1) = ρ x + (e i).1 := by
      intro x
      simp only [ρ, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
        (fun h ↦ False.elim (h (Finset.mem_univ _)))]
      simp
    have h_fib : (∑' x : Fin S.card → ℕ, phiWeight (πm.real {x}) (πm.real {x + Pi.single i 1}) *
          ((f ∘ ρ) (x + Pi.single i 1) - (f ∘ ρ) x) ^ 2) =
        ∑ g : G, ∑' x : {x : Fin S.card → ℕ // ρ x = g},
          phiWeight (πm.real {x.1}) (πm.real {x.1 + Pi.single i 1}) *
            (f (g + (e i).1) - f g) ^ 2 := by
      have h_nn : ∀ x : Fin S.card → ℕ, 0 ≤ phiWeight (πm.real {x}) (πm.real {x + Pi.single i 1}) *
          ((f ∘ ρ) (x + Pi.single i 1) - (f ∘ ρ) x) ^ 2 := fun x ↦
        mul_nonneg (phiWeight_nonneg measureReal_nonneg measureReal_nonneg) (sq_nonneg _)
      rw [real_tsum_fiberwise_of_nonneg h_nn h_term_sum ρ]
      refine Finset.sum_congr rfl fun g _ ↦ tsum_congr fun x ↦ ?_
      simp only [Function.comp_apply, h_rho_step x.1, x.2]
    rw [h_fib]
    refine Finset.sum_le_sum fun g _ ↦ ?_
    have h_sub_sum : Summable fun x : {x : Fin S.card → ℕ // ρ x = g} ↦
        phiWeight (πm.real {x.1}) (πm.real {x.1 + Pi.single i 1}) :=
      h_wt_sum.subtype _
    rw [h_sub_sum.tsum_mul_right]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have h_u_sum : Summable fun x : {x : Fin S.card → ℕ // ρ x = g} ↦ πm.real {x.1} :=
      hπ_sum.subtype _
    have h_v_sum : Summable fun x : {x : Fin S.card → ℕ // ρ x = g} ↦
        πm.real {x.1 + Pi.single i 1} := hπ_shift.subtype _
    have h_super := phiWeight_tsum_le h_u_sum h_v_sum (fun _ ↦ measureReal_nonneg)
      (fun _ ↦ measureReal_nonneg)
    have h_sum_eq : (∑' x : {x : Fin S.card → ℕ // ρ x = g}, πm.real {x.1}) =
        (abelianWalkPoissLaw μ t).real {g} := by
      have h_eq_pre : (abelianWalkPoissLaw μ t).real {g} =
          ∑' x : {x : Fin S.card → ℕ // ρ x = g}, πm.real {x.1} := by
        change (πm.map ρ).real {g} = _
        rw [measureReal_def, Measure.map_apply hρ_meas (measurableSet_singleton g),
          ← measureReal_def]
        have hunion : ρ ⁻¹' {g} = ⋃ x : {x : Fin S.card → ℕ // ρ x = g}, ({x.1} : Set _) := by
          ext y
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Subtype.exists]
          exact ⟨fun h ↦ ⟨y, h, rfl⟩, fun ⟨a, ha, hya⟩ ↦ hya ▸ ha⟩
        rw [hunion]
        exact measureReal_iUnion_of_pairwise (fun x y hxy ↦ by
            simp only [Set.disjoint_singleton, ne_eq]
            exact fun h ↦ hxy (Subtype.ext h))
          (fun _ ↦ measurableSet_singleton _)
      exact h_eq_pre.symm
    have h_sum_shift_le : (∑' x : {x : Fin S.card → ℕ // ρ x = g}, πm.real {x.1 + Pi.single i 1}) ≤
        (abelianWalkPoissLaw μ t).real {g + (e i).1} := by
      have h_inj_sub : Function.Injective
          (fun x : {x : Fin S.card → ℕ // ρ x = g} ↦
            (⟨x.1 + Pi.single i 1, by rw [h_rho_step x.1, x.2]⟩ :
              {y : Fin S.card → ℕ // ρ y = g + (e i).1})) := by
        intro a b hab
        exact Subtype.ext (h_inj (congrArg Subtype.val hab))
      have h_le_fib : (∑' x : {x : Fin S.card → ℕ // ρ x = g}, πm.real {x.1 + Pi.single i 1}) ≤
          ∑' y : {y : Fin S.card → ℕ // ρ y = g + (e i).1}, πm.real {y.1} :=
        tsum_comp_le_tsum_of_inj (hπ_sum.subtype _) (fun _ ↦ measureReal_nonneg) h_inj_sub
      have h_eq_fib : (∑' y : {y : Fin S.card → ℕ // ρ y = g + (e i).1}, πm.real {y.1}) =
          (abelianWalkPoissLaw μ t).real {g + (e i).1} := by
        change _ = (πm.map ρ).real {g + (e i).1}
        rw [measureReal_def, Measure.map_apply hρ_meas (measurableSet_singleton _),
          ← measureReal_def]
        have hunion : ρ ⁻¹' {g + (e i).1} =
            ⋃ y : {y : Fin S.card → ℕ // ρ y = g + (e i).1}, ({y.1} : Set _) := by
          ext z
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Subtype.exists]
          exact ⟨fun h ↦ ⟨z, h, rfl⟩, fun ⟨a, ha, hza⟩ ↦ hza ▸ ha⟩
        rw [hunion]
        exact (measureReal_iUnion_of_pairwise (fun x y hxy ↦ by
            simp only [Set.disjoint_singleton, ne_eq]
            exact fun h ↦ hxy (Subtype.ext h))
          (fun _ ↦ measurableSet_singleton _)).symm
      exact h_le_fib.trans_eq h_eq_fib
    calc ∑' x : {x : Fin S.card → ℕ // ρ x = g}, phiWeight (πm.real {x.1})
          (πm.real {x.1 + Pi.single i 1})
        ≤ phiWeight (∑' x : {x : Fin S.card → ℕ // ρ x = g}, πm.real {x.1})
            (∑' x : {x : Fin S.card → ℕ // ρ x = g}, πm.real {x.1 + Pi.single i 1}) := h_super
      _ = phiWeight ((abelianWalkPoissLaw μ t).real {g})
            (∑' x : {x : Fin S.card → ℕ // ρ x = g}, πm.real {x.1 + Pi.single i 1}) := by
          rw [h_sum_eq]
      _ ≤ phiWeight ((abelianWalkPoissLaw μ t).real {g})
            ((abelianWalkPoissLaw μ t).real {g + (e i).1}) :=
          phiWeight_mono_right measureReal_nonneg (tsum_nonneg fun _ ↦ measureReal_nonneg)
            h_sum_shift_le
  rw [hvar]
  calc Var[f ∘ ρ; πm]
      ≤ ∑ i : Fin S.card, psiPoincare (r i) *
          ∑' x : Fin S.card → ℕ, phiWeight (πm.real {x}) (πm.real {x + Pi.single i 1}) *
            ((f ∘ ρ) (x + Pi.single i 1) - (f ∘ ρ) x) ^ 2 := htensor
    _ ≤ ∑ i : Fin S.card, (μ.real {(e i).1} * psiIDI μ t) *
          ∑ g : G, phiWeight ((abelianWalkPoissLaw μ t).real {g})
              ((abelianWalkPoissLaw μ t).real {g + (e i).1}) * (f (g + (e i).1) - f g) ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        refine mul_le_mul (psiPoincare_le_mul_psiIDI ht (mem_measureSupport.mp (e i).2))
          (h_fiber_proj i) (tsum_nonneg fun _ ↦ mul_nonneg
            (phiWeight_nonneg measureReal_nonneg measureReal_nonneg) (sq_nonneg _))
          (mul_nonneg measureReal_nonneg (psiIDI_pos μ ht).le)
    _ = psiIDI μ t * ∑ i : Fin S.card, ∑ g : G,
          μ.real {(e i).1} * phiWeight ((abelianWalkPoissLaw μ t).real {g})
            ((abelianWalkPoissLaw μ t).real {g + (e i).1}) * (f (g + (e i).1) - f g) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ ↦ by ring
    _ = psiIDI μ t * ∑ g : G, ∑ s : G,
          μ.real {s} * phiWeight ((abelianWalkPoissLaw μ t).real {g})
            ((abelianWalkPoissLaw μ t).real {g + s}) * (f (g + s) - f g) ^ 2 := by
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        have h_supp : (∑ i : Fin S.card, μ.real {(e i).1} *
              phiWeight ((abelianWalkPoissLaw μ t).real {g})
                ((abelianWalkPoissLaw μ t).real {g + (e i).1}) * (f (g + (e i).1) - f g) ^ 2) =
            ∑ s ∈ S, μ.real {s} * phiWeight ((abelianWalkPoissLaw μ t).real {g})
              ((abelianWalkPoissLaw μ t).real {g + s}) * (f (g + s) - f g) ^ 2 := by
          rw [← Finset.sum_coe_sort S]
          exact Fintype.sum_equiv S.equivFin.symm _ (fun s : S ↦ μ.real {s.1} *
            phiWeight ((abelianWalkPoissLaw μ t).real {g})
              ((abelianWalkPoissLaw μ t).real {g + s.1}) * (f (g + s.1) - f g) ^ 2) (fun _ ↦ rfl)
        rw [h_supp]
        refine Finset.sum_subset (Finset.subset_univ S) fun s _ hs ↦ ?_
        rw [mem_measureSupport] at hs
        have hzero : μ.real {s} = 0 := le_antisymm (not_lt.mp hs) measureReal_nonneg
        simp [hzero]

private lemma summable_pi_exp {d : ℕ} {a : Fin d → ℝ} (ha : ∀ i, 0 ≤ a i) :
    Summable fun y : Fin d → ℕ ↦ ∏ j : Fin d, (a j) ^ (y j) / (Nat.factorial (y j) : ℝ) := by
  refine summable_of_sum_le (c := ∏ j : Fin d, Real.exp (a j))
    (fun y ↦ Finset.prod_nonneg fun j _ ↦ by have := ha j; positivity) fun F ↦ ?_
  let M : ℕ := F.sup fun y ↦ Finset.univ.sup fun j ↦ y j
  have hF_sub : F ⊆ Fintype.piFinset fun _ : Fin d ↦ Finset.range (M + 1) := by
    intro y hy
    rw [Fintype.mem_piFinset]
    intro j
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact le_trans (Finset.le_sup (f := fun j ↦ y j) (Finset.mem_univ j))
      (Finset.le_sup (f := fun y ↦ Finset.univ.sup fun j ↦ y j) hy)
  calc ∑ y ∈ F, ∏ j : Fin d, (a j) ^ (y j) / (Nat.factorial (y j) : ℝ)
      ≤ ∑ y ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (M + 1)),
          ∏ j : Fin d, (a j) ^ (y j) / (Nat.factorial (y j) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hF_sub
          (fun y _ _ ↦ Finset.prod_nonneg fun j _ ↦ by have := ha j; positivity)
    _ = ∏ j : Fin d, ∑ k ∈ Finset.range (M + 1), (a j) ^ k / (Nat.factorial k : ℝ) :=
        (Finset.prod_univ_sum (fun _ : Fin d ↦ Finset.range (M + 1))
          (fun j k ↦ (a j) ^ k / (Nat.factorial k : ℝ))).symm
    _ ≤ ∏ j : Fin d, Real.exp (a j) := by
        refine Finset.prod_le_prod₀ (fun j _ ↦ Finset.sum_nonneg fun k _ ↦ by
          have := ha j; positivity) fun j _ ↦ Real.sum_le_exp_of_nonneg (ha j) (M + 1)

/-- Explicit Poisson-mixture formula for the singleton probability $\mu_t(\{g\})$ of the
continuous-time abelian random walk law `ProbabilityTheory.abelianWalkPoissLaw` at $t \ge 0$. -/
theorem abelianWalkPoissLaw_real_singleton_eq_exp_tsum [DecidableEq G] (μ : Measure G)
    [IsProbabilityMeasure μ] {t : ℝ} (ht : 0 ≤ t) (g : G) :
    (abelianWalkPoissLaw μ t).real {g} =
      Real.exp (-t) * ∑' x : Fin (measureSupport μ).card → ℕ,
        if (∑ i, x i • ((measureSupport μ).equivFin.symm i).1) = g then
          ∏ i : Fin (measureSupport μ).card,
            (t * μ.real {((measureSupport μ).equivFin.symm i).1}) ^ (x i) /
              (Nat.factorial (x i) : ℝ)
        else 0 := by
  let S := measureSupport μ
  let e := S.equivFin.symm
  let ρ : (Fin S.card → ℕ) → G := fun x ↦ ∑ i, x i • (e i).1
  let πi : Fin S.card → Measure ℕ := fun i ↦ poissonMeasure (t * μ.real {(e i).1}).toNNReal
  let πm : Measure (Fin S.card → ℕ) := Measure.pi πi
  have huniv_G : (⋃ a : G, ({a} : Set G)) = Set.univ := by ext x; simp
  have h_sum_r : ∑ i : Fin S.card, μ.real {(e i).1} = 1 := by
    have h_coe : ∑ i : Fin S.card, μ.real {(e i).1} = ∑ s ∈ S, μ.real {s} := by
      rw [← Finset.sum_coe_sort S]
      exact Fintype.sum_equiv S.equivFin.symm _ (fun s : S ↦ μ.real {s.1}) (fun _ ↦ rfl)
    rw [h_coe]
    refine (Finset.sum_subset (Finset.subset_univ S) fun s _ hs ↦ ?_).trans ?_
    · rw [mem_measureSupport] at hs
      exact le_antisymm (not_lt.mp hs) measureReal_nonneg
    · rw [← measureReal_biUnion_finset (fun a _ b _ hab ↦ by simp [hab])
        (fun a _ ↦ measurableSet_singleton a)]
      simp [huniv_G]
  have h_exp : (∏ i : Fin S.card, Real.exp (-(t * μ.real {(e i).1}))) = Real.exp (-t) := by
    rw [← Real.exp_sum]
    congr 1
    simp_rw [← neg_mul, ← Finset.mul_sum, h_sum_r, mul_one]
  have h_term : ∀ x : Fin S.card → ℕ,
      πm.real {x} = Real.exp (-t) * ∏ i : Fin S.card,
        (t * μ.real {(e i).1}) ^ (x i) / (Nat.factorial (x i) : ℝ) := by
    intro x
    have huniv : ({x} : Set (Fin S.card → ℕ)) = Set.pi Set.univ fun i ↦ ({x i} : Set ℕ) := by
      ext y; simp [funext_iff]
    rw [measureReal_def, show πm = Measure.pi πi from rfl, huniv, Measure.pi_pi,
      ENNReal.toReal_prod]
    have h_fac : ∀ i : Fin S.card, ((πi i) {x i}).toReal =
        Real.exp (-(t * μ.real {(e i).1})) *
          ((t * μ.real {(e i).1}) ^ (x i) / (Nat.factorial (x i) : ℝ)) := fun i ↦ by
      rw [← measureReal_def]
      dsimp [πi]
      rw [poissonMeasure_real_singleton,
        Real.coe_toNNReal _ (mul_nonneg ht measureReal_nonneg), mul_div_assoc]
    simp_rw [h_fac, Finset.prod_mul_distrib, h_exp]
  have h_fib : (abelianWalkPoissLaw μ t).real {g} =
      ∑' x : Fin S.card → ℕ, if ρ x = g then πm.real {x} else 0 := by
    change (πm.map ρ).real {g} = _
    rw [measureReal_def, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton g),
      ← measureReal_def]
    have hunion : ρ ⁻¹' {g} = ⋃ x : Fin S.card → ℕ, if ρ x = g then ({x} : Set _) else ∅ := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion]
      constructor
      · intro hy; exact ⟨y, by simp [hy]⟩
      · rintro ⟨x, hx⟩
        split_ifs at hx with h
        · rw [Set.mem_singleton_iff] at hx; subst hx; exact h
        · exact False.elim (Set.notMem_empty _ hx)
    have hdisj : Pairwise fun x y : Fin S.card → ℕ ↦
        Disjoint (if ρ x = g then ({x} : Set _) else ∅)
          (if ρ y = g then ({y} : Set _) else ∅) := by
      intro x y hxy
      by_cases hx : ρ x = g <;> by_cases hy : ρ y = g <;> simp [hx, hy, hxy]
    have hm : ∀ x : Fin S.card → ℕ,
        MeasurableSet (if ρ x = g then ({x} : Set _) else ∅) := fun x ↦ by
      split_ifs <;> simp
    rw [hunion, measureReal_iUnion_of_pairwise hdisj hm]
    refine tsum_congr fun x ↦ ?_
    split_ifs <;> simp
  rw [h_fib, ← tsum_mul_left]
  refine tsum_congr fun x ↦ ?_
  split_ifs <;> simp [h_term x, e, S]

/-- **Kolmogorov forward / Fokker–Planck equation** (`\label{def:L}`, Sec. 4):
$\frac{\mathrm{d}}{\mathrm{d}t}\mu_t(g) = (\mathcal{L}^\top \mu_t)(g)
= \sum_{s \in G} \mu(s)\,[\mu_t(g - s) - \mu_t(g)]$. -/
theorem abelianWalkPoissLaw_hasDerivAt (μ : Measure G) [IsProbabilityMeasure μ]
    {t : ℝ} (ht : 0 < t) (g : G) :
    HasDerivAt (fun τ ↦ (abelianWalkPoissLaw μ τ).real {g})
      (∑ s : G, μ.real {s} *
        ((abelianWalkPoissLaw μ t).real {g - s} - (abelianWalkPoissLaw μ t).real {g}))
      t := by
  classical
  let S := measureSupport μ
  let e := S.equivFin.symm
  let ρ : (Fin S.card → ℕ) → G := fun x ↦ ∑ i, x i • (e i).1
  let r : Fin S.card → ℝ := fun i ↦ μ.real {(e i).1}
  let term : (Fin S.card → ℕ) → ℝ → ℝ := fun x z ↦
    if ρ x = g then ∏ i : Fin S.card, (z * r i) ^ (x i) / (Nat.factorial (x i) : ℝ) else 0
  let term' : (Fin S.card → ℕ) → ℝ → ℝ := fun x z ↦
    if ρ x = g then ∑ i : Fin S.card,
      (if x i = 0 then 0 else r i * (z * r i) ^ (x i - 1) / (Nat.factorial (x i - 1) : ℝ)) *
        ∏ j ∈ Finset.univ.erase i, (z * r j) ^ (x j) / (Nat.factorial (x j) : ℝ)
    else 0
  let T : ℝ := t + 1
  have hT : 0 < T := by linarith
  let u_i : Fin S.card → (Fin S.card → ℕ) → ℝ := fun i x ↦
    (if x i = 0 then 0 else r i * (T * r i) ^ (x i - 1) / (Nat.factorial (x i - 1) : ℝ)) *
      ∏ j ∈ Finset.univ.erase i, (T * r j) ^ (x j) / (Nat.factorial (x j) : ℝ)
  let u : (Fin S.card → ℕ) → ℝ := fun x ↦ ∑ i : Fin S.card, u_i i x
  have h_fac_deriv : ∀ (i : Fin S.card) (k : ℕ) (z : ℝ),
      HasDerivAt (fun τ ↦ (τ * r i) ^ k / (Nat.factorial k : ℝ))
        (if k = 0 then 0 else r i * (z * r i) ^ (k - 1) / (Nat.factorial (k - 1) : ℝ)) z := by
    intro i k z
    rcases k with _ | m
    · simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, ↓reduceIte]
      exact hasDerivAt_const z 1
    · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one]
      have h1 : HasDerivAt (fun τ ↦ τ * r i) (r i) z := by
        simpa using (hasDerivAt_id z).mul_const (r i)
      have h2 := (h1.pow (m + 1)).div_const (Nat.factorial (m + 1) : ℝ)
      convert h2 using 1
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
      have h_ne : (m : ℝ) + 1 ≠ 0 := by positivity
      have h_fac_ne : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      field_simp
  have h_prod_deriv : ∀ x z, HasDerivAt (term x) (term' x z) z := by
    intro x z
    dsimp [term, term']
    by_cases hx : ρ x = g
    · simp only [hx, ↓reduceIte]
      have h_fin := HasDerivAt.fun_finsetProd (u := Finset.univ) (x := z)
        (fun i _ ↦ h_fac_deriv i (x i) z)
      convert h_fin using 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_eq_mul, mul_comm]
    · simp only [hx, ↓reduceIte]
      exact hasDerivAt_const z 0
  have hu_i_summable : ∀ i : Fin S.card, Summable (u_i i) := fun i ↦ by
    let F : (Fin S.card → ℕ) → ℝ := fun y ↦
      r i * ∏ j : Fin S.card, (T * r j) ^ (y j) / (Nat.factorial (y j) : ℝ)
    have hF_summ : Summable F :=
      (summable_pi_exp (fun j ↦ mul_nonneg hT.le measureReal_nonneg)).mul_left (r i)
    let φ0 : (Fin S.card → ℕ) → (Fin S.card → ℕ) := fun x ↦ Function.update x i (x i - 1)
    have hF_nn : ∀ y, 0 ≤ F y := fun y ↦ mul_nonneg measureReal_nonneg
      (Finset.prod_nonneg fun j _ ↦ by have hr_nn : 0 ≤ r j := measureReal_nonneg; positivity)
    have hu_nn : ∀ x, 0 ≤ u_i i x := fun x ↦ by
      dsimp [u_i]
      refine mul_nonneg ?_ (Finset.prod_nonneg fun j _ ↦ by
        have hr_nn : 0 ≤ r j := measureReal_nonneg; positivity)
      by_cases hxi : x i = 0
      · simp [hxi]
      · simp only [hxi, ↓reduceIte]; have hr_nn : 0 ≤ r i := measureReal_nonneg; positivity
    refine summable_of_sum_le (c := ∑' y, F y) hu_nn fun s ↦ ?_
    let s' := s.filter (fun x ↦ x i ≠ 0)
    have hs_eq : ∑ x ∈ s, u_i i x = ∑ x ∈ s', F (φ0 x) := by
      rw [← Finset.sum_filter_add_sum_filter_not s (fun x ↦ x i ≠ 0)]
      have h0 : ∑ x ∈ s.filter (fun x ↦ ¬ x i ≠ 0), u_i i x = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hxi : x i = 0 := by simpa using (Finset.mem_filter.mp hx).2
        simp [u_i, hxi]
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxi : x i ≠ 0 := (Finset.mem_filter.mp hx).2
      dsimp [u_i, F, φ0]
      simp only [hxi, ↓reduceIte]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
      simp_rw [mul_div_assoc]
      rw [← mul_assoc]
      congr 1
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      simp [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rw [hs_eq, ← Finset.sum_image (f := F) (g := φ0) (fun a ha b hb hab ↦ by
      have ha' : a i ≠ 0 := (Finset.mem_filter.mp ha).2
      have hb' : b i ≠ 0 := (Finset.mem_filter.mp hb).2
      ext j
      by_cases hj : j = i
      · subst hj
        have h_eq := congrFun hab j
        simp only [φ0, Function.update_self] at h_eq
        omega
      · simpa [φ0, Function.update_of_ne hj] using congrFun hab j)]
    exact hF_summ.sum_le_tsum _ (fun y _ ↦ hF_nn y)
  have hu_summable : Summable u := summable_sum fun i _ ↦ hu_i_summable i
  have hu_i_nn : ∀ i x, 0 ≤ u_i i x := fun i x ↦ by
    dsimp [u_i]
    refine mul_nonneg ?_ (Finset.prod_nonneg fun j _ ↦ by
      have hr_nn : 0 ≤ r j := measureReal_nonneg; positivity)
    by_cases hxi : x i = 0
    · simp [hxi]
    · simp only [hxi, ↓reduceIte]; have hr_nn : 0 ≤ r i := measureReal_nonneg; positivity
  have h_bound : ∀ x z, z ∈ Set.Ioo 0 T → ‖term' x z‖ ≤ u x := by
    intro x z hz
    have hz_nn : 0 ≤ z := hz.1.le
    have hz_le : z ≤ T := hz.2.le
    dsimp [term', u]
    by_cases hx : ρ x = g
    · simp only [hx, ↓reduceIte]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [abs_mul, Finset.abs_prod]
      refine mul_le_mul ?_ (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ ?_)
        (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) ?_
      · by_cases hxi : x i = 0
        · simp [hxi]
        · simp only [hxi, ↓reduceIte]
          have hr_nn : 0 ≤ r i := measureReal_nonneg
          rw [abs_of_nonneg (by positivity)]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hz_nn hr_nn)
              (mul_le_mul_of_nonneg_right hz_le hr_nn) _) hr_nn) (by positivity)
      · have hr_nn : 0 ≤ r j := measureReal_nonneg
        rw [abs_of_nonneg (by positivity)]
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hz_nn hr_nn)
          (mul_le_mul_of_nonneg_right hz_le hr_nn) _) (by positivity)
      · by_cases hxi : x i = 0
        · simp [hxi]
        · simp only [hxi, ↓reduceIte]; have hr_nn : 0 ≤ r i := measureReal_nonneg; positivity
    · simp only [hx, ↓reduceIte]
      rw [abs_zero]
      exact Finset.sum_nonneg fun i _ ↦ hu_i_nn i x
  have h_summ0 : Summable fun x : Fin S.card → ℕ ↦ term x t := by
    have h_nn_prod := summable_pi_exp (fun j ↦ mul_nonneg ht.le (measureReal_nonneg : 0 ≤ r j))
    refine Summable.of_nonneg_of_le (fun x ↦ ?_) (fun x ↦ ?_) h_nn_prod
    · dsimp [term]; split_ifs
      · refine Finset.prod_nonneg fun i _ ↦ ?_
        have hr_nn : 0 ≤ r i := measureReal_nonneg; positivity
      · exact le_rfl
    · dsimp [term]; split_ifs
      · exact le_rfl
      · refine Finset.prod_nonneg fun i _ ↦ ?_
        have hr_nn : 0 ≤ r i := measureReal_nonneg; positivity
  have h_tsum_deriv := hasDerivAt_tsum_of_isPreconnected hu_summable isOpen_Ioo isPreconnected_Ioo
    (fun x y _ ↦ h_prod_deriv x y) h_bound (⟨ht, by linarith⟩ : t ∈ Set.Ioo 0 T) h_summ0
    ⟨ht, by linarith⟩
  have h_exp_deriv : HasDerivAt (fun τ ↦ Real.exp (-τ)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_neg t).exp
  have h_prod := h_exp_deriv.mul h_tsum_deriv
  have h_ev : (fun τ ↦ (abelianWalkPoissLaw μ τ).real {g}) =ᶠ[nhds t]
      fun τ ↦ Real.exp (-τ) * ∑' x : Fin S.card → ℕ, term x τ := by
    filter_upwards [eventually_gt_nhds ht] with τ hτ
    exact abelianWalkPoissLaw_real_singleton_eq_exp_tsum μ hτ.le g
  have h_deriv_eq := h_prod.congr_of_eventuallyEq h_ev
  have h_sum_term' : (∑' x : Fin S.card → ℕ, term' x t) =
      ∑ i : Fin S.card, r i * ∑' y : Fin S.card → ℕ,
        if ρ y = g - (e i).1 then
          ∏ j : Fin S.card, (t * r j) ^ (y j) / (Nat.factorial (y j) : ℝ)
        else 0 := by
    have h_summ_i : ∀ i : Fin S.card, Summable fun x : Fin S.card → ℕ ↦
        if ρ x = g then
          (if x i = 0 then 0 else r i * (t * r i) ^ (x i - 1) / (Nat.factorial (x i - 1) : ℝ)) *
            ∏ j ∈ Finset.univ.erase i, (t * r j) ^ (x j) / (Nat.factorial (x j) : ℝ)
        else 0 := fun i ↦ by
      have ht_le : t ≤ T := by linarith
      refine Summable.of_nonneg_of_le (fun x ↦ ?_) (fun x ↦ ?_) (hu_i_summable i)
      · by_cases hg : ρ x = g
        · simp only [hg, ↓reduceIte]
          by_cases hxi : x i = 0
          · simp [hxi]
          · simp only [hxi, ↓reduceIte]
            refine mul_nonneg (by have := (measureReal_nonneg : 0 ≤ r i); positivity)
              (Finset.prod_nonneg fun j _ ↦ by have := (measureReal_nonneg : 0 ≤ r j); positivity)
        · simp [hg]
      · by_cases hg : ρ x = g
        · simp only [hg, ↓reduceIte]
          dsimp [u_i]
          by_cases hxi : x i = 0
          · simp [hxi]
          · simp only [hxi, ↓reduceIte]
            refine mul_le_mul ?_ (Finset.prod_le_prod₀ (fun j _ ↦ by
                have hrj : 0 ≤ r j := measureReal_nonneg; positivity) fun j _ ↦ ?_)
              (Finset.prod_nonneg fun j _ ↦ by
                have hrj : 0 ≤ r j := measureReal_nonneg; positivity)
              (by have hri : 0 ≤ r i := measureReal_nonneg; positivity)
            · have hr_nn : 0 ≤ r i := measureReal_nonneg
              exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right ht_le hr_nn) _) hr_nn)
                (by positivity)
            · have hr_nn : 0 ≤ r j := measureReal_nonneg
              exact div_le_div_of_nonneg_right
                (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right ht_le hr_nn) _)
                (by positivity)
        · simp only [hg, ↓reduceIte]
          exact hu_i_nn i x
    have h_swap : (∑' x : Fin S.card → ℕ, term' x t) =
        ∑ i : Fin S.card, ∑' x : Fin S.card → ℕ,
          if ρ x = g then
            (if x i = 0 then 0 else r i * (t * r i) ^ (x i - 1) / (Nat.factorial (x i - 1) : ℝ)) *
              ∏ j ∈ Finset.univ.erase i, (t * r j) ^ (x j) / (Nat.factorial (x j) : ℝ)
          else 0 := by
      have h_eq : (fun x : Fin S.card → ℕ ↦ term' x t) = fun x ↦
          ∑ i : Fin S.card, if ρ x = g then
            (if x i = 0 then 0 else r i * (t * r i) ^ (x i - 1) / (Nat.factorial (x i - 1) : ℝ)) *
              ∏ j ∈ Finset.univ.erase i, (t * r j) ^ (x j) / (Nat.factorial (x j) : ℝ)
          else 0 := by
        ext x
        dsimp [term']
        split_ifs <;> simp
      rw [h_eq, Summable.tsum_finsetSum (fun i _ ↦ h_summ_i i)]
    rw [h_swap]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let shift : (Fin S.card → ℕ) → (Fin S.card → ℕ) := fun y ↦ y + Pi.single i 1
    have h_shift_inj : Function.Injective shift := by
      intro a b hab
      ext j
      have hj := congrFun hab j
      dsimp [shift] at hj
      omega
    have h_rho_shift : ∀ y : Fin S.card → ℕ, ρ (shift y) = g ↔ ρ y = g - (e i).1 := by
      intro y
      have h_sum : ρ (shift y) = ρ y + (e i).1 := by
        simp only [ρ, shift, Pi.add_apply, add_smul, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
          (fun h ↦ False.elim (h (Finset.mem_univ _)))]
        simp
      rw [h_sum, eq_sub_iff_add_eq]
    have h_outside : Function.support (fun x : Fin S.card → ℕ ↦
        if ρ x = g then
          (if x i = 0 then 0 else r i * (t * r i) ^ (x i - 1) / (Nat.factorial (x i - 1) : ℝ)) *
            ∏ j ∈ Finset.univ.erase i, (t * r j) ^ (x j) / (Nat.factorial (x j) : ℝ)
        else 0) ⊆ Set.range shift := by
      intro x hx
      rw [Function.mem_support, ne_eq] at hx
      have hxi : x i ≠ 0 := fun h0 ↦ hx (by simp [h0])
      refine ⟨Function.update x i (x i - 1), ?_⟩
      ext j
      by_cases hj : j = i
      · subst hj
        simp only [shift, Pi.add_apply, Function.update_self, Pi.single_eq_same]
        omega
      · simp [shift, Function.update_of_ne hj, Pi.single_eq_of_ne hj]
    rw [← h_shift_inj.tsum_eq h_outside, ← tsum_mul_left]
    refine tsum_congr fun y ↦ ?_
    simp only [h_rho_shift y]
    by_cases hy : ρ y = g - (e i).1
    · simp only [hy, ↓reduceIte, shift, Pi.add_apply, Pi.single_eq_same, Nat.add_sub_cancel]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp_rw [mul_div_assoc]
      rw [← mul_assoc]
      congr 1
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      simp [Pi.single_eq_of_ne (Finset.mem_erase.mp hj).1]
    · simp [hy]
  convert h_deriv_eq using 1
  have h_walk_g : (abelianWalkPoissLaw μ t).real {g} =
      Real.exp (-t) * ∑' x : Fin S.card → ℕ, term x t :=
    abelianWalkPoissLaw_real_singleton_eq_exp_tsum μ ht.le g
  have h_walk_gs : ∀ i : Fin S.card, (abelianWalkPoissLaw μ t).real {g - (e i).1} =
      Real.exp (-t) * ∑' y : Fin S.card → ℕ,
        if ρ y = g - (e i).1 then
          ∏ j : Fin S.card, (t * r j) ^ (y j) / (Nat.factorial (y j) : ℝ)
        else 0 := fun i ↦ abelianWalkPoissLaw_real_singleton_eq_exp_tsum μ ht.le (g - (e i).1)
  have huniv_G : (⋃ a : G, ({a} : Set G)) = Set.univ := by ext x; simp
  have h_sum_r1 : ∑ i : Fin S.card, r i = 1 := by
    have h_coe : ∑ i : Fin S.card, μ.real {(e i).1} = ∑ s ∈ S, μ.real {s} := by
      rw [← Finset.sum_coe_sort S]
      exact Fintype.sum_equiv S.equivFin.symm _ (fun s : S ↦ μ.real {s.1}) (fun _ ↦ rfl)
    rw [show (∑ i : Fin S.card, r i) = ∑ i : Fin S.card, μ.real {(e i).1} from rfl, h_coe]
    refine (Finset.sum_subset (Finset.subset_univ S) fun s _ hs ↦ ?_).trans ?_
    · rw [mem_measureSupport] at hs
      exact le_antisymm (not_lt.mp hs) measureReal_nonneg
    · rw [← measureReal_biUnion_finset (fun a _ b _ hab ↦ by simp [hab])
        (fun a _ ↦ measurableSet_singleton a)]
      simp [huniv_G]
  have h_lhs :
      (∑ s : G, μ.real {s} *
        ((abelianWalkPoissLaw μ t).real {g - s} - (abelianWalkPoissLaw μ t).real {g})) =
      ∑ i : Fin S.card,
        r i *
          ((abelianWalkPoissLaw μ t).real {g - (e i).1} - (abelianWalkPoissLaw μ t).real {g}) := by
    have h_supp :
        (∑ s ∈ S, μ.real {s} *
          ((abelianWalkPoissLaw μ t).real {g - s} - (abelianWalkPoissLaw μ t).real {g})) =
        ∑ s : G, μ.real {s} *
          ((abelianWalkPoissLaw μ t).real {g - s} - (abelianWalkPoissLaw μ t).real {g}) := by
      refine Finset.sum_subset (Finset.subset_univ S) fun s _ hs ↦ ?_
      rw [mem_measureSupport] at hs
      have hzero : μ.real {s} = 0 := le_antisymm (not_lt.mp hs) measureReal_nonneg
      simp [hzero]
    rw [← h_supp, ← Finset.sum_coe_sort S]
    exact (Fintype.sum_equiv S.equivFin.symm _ (fun s : S ↦ μ.real {s.1} *
      ((abelianWalkPoissLaw μ t).real {g - s.1} - (abelianWalkPoissLaw μ t).real {g}))
      (fun _ ↦ rfl)).symm
  rw [h_lhs]
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h_sum_r1, one_mul]
  rw [h_walk_g, h_sum_term', Finset.mul_sum]
  simp_rw [h_walk_gs]
  rw [sub_eq_add_neg, add_comm]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Derivative of the Shannon entropy $\mathrm{Ent}(X_t)$ along the continuous-time abelian random
walk (`draft.tex`, line 345). -/
theorem abelianWalk_entropy_hasDerivAt (μ : Measure G) [IsProbabilityMeasure μ]
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ ↦ shannonEntropy (abelianWalkPoissLaw μ τ))
      (∑ s : G, μ.real {s} * ∑ g : G,
        ((abelianWalkPoissLaw μ t).real {g + s} - (abelianWalkPoissLaw μ t).real {g} -
          (abelianWalkPoissLaw μ t).real {g} *
            Real.log ((abelianWalkPoissLaw μ t).real {g + s} /
              (abelianWalkPoissLaw μ t).real {g}))) t := by
  let p : G → ℝ → ℝ := fun g τ ↦ (abelianWalkPoissLaw μ τ).real {g}
  let p' : G → ℝ := fun g ↦
    ∑ s : G, μ.real {s} * (p (g - s) t - p g t)
  have hp_deriv : ∀ g : G, HasDerivAt (p g) (p' g) t := fun g ↦
    abelianWalkPoissLaw_hasDerivAt μ ht g
  have h_term_deriv : ∀ g : G,
      HasDerivAt (fun τ ↦ - p g τ * Real.log (p g τ)) (- p' g * (Real.log (p g t) + 1)) t := by
    intro g
    by_cases hg : 0 < p g t
    · have hlog : HasDerivAt (fun τ ↦ Real.log (p g τ)) (p' g / p g t) t :=
        (hp_deriv g).log hg.ne'
      have hmul := (hp_deriv g).neg.mul hlog
      convert hmul using 1
      rw [Pi.neg_apply]
      field_simp [hg.ne']
      ring
    · have h_zero : ∀ τ, 0 < τ → p g τ = 0 := fun τ hτ ↦ by
        have hiff := abelianWalkPoissLaw_real_singleton_pos_iff_submonoid (μ := μ) (g := g) hτ
        have hnot : ¬ ∃ x : Fin (measureSupport μ).card → ℕ,
            (∑ i, x i • ((measureSupport μ).equivFin.symm i).1) = g := by
          rw [← abelianWalkPoissLaw_real_singleton_pos_iff_submonoid (μ := μ) (g := g) ht]
          exact hg
        exact le_antisymm (not_lt.mp (fun h ↦ hnot (hiff.mp h))) measureReal_nonneg
      have hp'0 : p' g = 0 := by
        dsimp [p']
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        by_cases hs : s ∈ measureSupport μ
        · have hg0 : p g t = 0 := h_zero t ht
          have hgs0 : p (g - s) t = 0 := by
            by_contra hpos
            have hpos' : 0 < p (g - s) t := lt_of_le_of_ne measureReal_nonneg (Ne.symm hpos)
            have h_add := (abelianWalkPoissLaw_real_singleton_pos_add_iff (μ := μ) ht (g := g - s)
              hs).mpr hpos'
            rw [sub_add_cancel] at h_add
            exact hg h_add
          simp [hg0, hgs0]
        · rw [mem_measureSupport] at hs
          have hμ0 : μ.real {s} = 0 := le_antisymm (not_lt.mp hs) measureReal_nonneg
          simp [hμ0]
      have h_ev : (fun τ ↦ - p g τ * Real.log (p g τ)) =ᶠ[nhds t] fun _ ↦ 0 := by
        filter_upwards [eventually_gt_nhds ht] with τ hτ
        simp [h_zero τ hτ]
      rw [hp'0, neg_zero, zero_mul]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq h_ev
  have h_sum_deriv : HasDerivAt (fun τ ↦ shannonEntropy (abelianWalkPoissLaw μ τ))
      (∑ g : G, - p' g * (Real.log (p g t) + 1)) t := by
    simpa [shannonEntropy, p] using HasDerivAt.fun_sum (u := Finset.univ) fun g _ ↦ h_term_deriv g
  convert h_sum_deriv using 1
  have h_sum_p' : ∑ g : G, p' g = 0 := by
    dsimp [p']
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [← Finset.mul_sum]
    have h_bij : ∑ g : G, p (g - s) t = ∑ g : G, p g t :=
      Equiv.sum_comp (Equiv.subRight s) (fun g ↦ p g t)
    simp [Finset.sum_sub_distrib, h_bij]
  have h_sum_p_bij : ∀ s : G, ∑ g : G, p (g + s) t = ∑ g : G, p g t := fun s ↦
    Equiv.sum_comp (Equiv.addRight s) (fun g ↦ p g t)
  have h_simp1 : ∑ g : G, - p' g * (Real.log (p g t) + 1) =
      ∑ g : G, - p' g * Real.log (p g t) := by
    have : (∑ g : G, - p' g * (Real.log (p g t) + 1)) =
        (∑ g : G, - p' g * Real.log (p g t)) - ∑ g : G, p' g := by
      simp_rw [mul_add, mul_one, Finset.sum_add_distrib, neg_mul, Finset.sum_neg_distrib,
        ← sub_eq_add_neg]
    rw [this, h_sum_p', sub_zero]
  rw [h_simp1]
  have h_neg_sum : ∀ g : G, - p' g = ∑ s : G, - (μ.real {s} * (p (g - s) t - p g t)) :=
    fun g ↦ by simp [p', Finset.sum_neg_distrib]
  simp_rw [h_neg_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hs : s ∈ measureSupport μ
  · have h_rew : (∑ g : G, - (μ.real {s} * (p (g - s) t - p g t)) * Real.log (p g t)) =
        μ.real {s} * ∑ g : G, (p g t * Real.log (p g t) - p (g - s) t * Real.log (p g t)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ ↦ by ring
    rw [h_rew]
    congr 1
    have h_shift : ∑ g : G, p (g - s) t * Real.log (p g t) =
        ∑ g : G, p g t * Real.log (p (g + s) t) := by
      refine (Equiv.sum_comp (Equiv.addRight s)
        (fun g ↦ p (g - s) t * Real.log (p g t))).symm.trans ?_
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      simp
    have h_rhs : (∑ g : G, (p g t * Real.log (p g t) - p (g - s) t * Real.log (p g t))) =
        ∑ g : G, (p g t * Real.log (p g t) - p g t * Real.log (p (g + s) t)) := by
      rw [Finset.sum_sub_distrib, h_shift, ← Finset.sum_sub_distrib]
    rw [h_rhs]
    have h_zero_diff : ∑ g : G, (p (g + s) t - p g t) = 0 := by
      rw [Finset.sum_sub_distrib, h_sum_p_bij s, sub_self]
    have h_term : ∀ g : G,
        p (g + s) t - p g t - p g t * Real.log (p (g + s) t / p g t) =
          (p (g + s) t - p g t) + (p g t * Real.log (p g t) - p g t * Real.log (p (g + s) t)) := by
      intro g
      by_cases hg : 0 < p g t
      · have hgs : 0 < p (g + s) t :=
          (abelianWalkPoissLaw_real_singleton_pos_add_iff (μ := μ) ht hs).mpr hg
        rw [Real.log_div hgs.ne' hg.ne']
        ring
      · have hg0 : p g t = 0 := le_antisymm (not_lt.mp hg) measureReal_nonneg
        have hgs0 : p (g + s) t = 0 := by
          by_contra hpos
          have hpos' : 0 < p (g + s) t := lt_of_le_of_ne measureReal_nonneg (Ne.symm hpos)
          exact hg ((abelianWalkPoissLaw_real_singleton_pos_add_iff (μ := μ) ht hs).mp hpos')
        simp [hg0, hgs0]
    dsimp only [p] at h_zero_diff h_term
    simp_rw [h_term, Finset.sum_add_distrib, h_zero_diff, zero_add]
    rfl
  · rw [mem_measureSupport] at hs
    have hμ0 : μ.real {s} = 0 := le_antisymm (not_lt.mp hs) measureReal_nonneg
    simp [hμ0]

/-- **Theorem 3 (`\label{th:IDI}`): Universal information-theoretic differential inequality (IDI)**
for continuous-time abelian random walks:
$\mathrm{Varent}(X_t) \le \Psi(t)\,\frac{\mathrm{d}}{\mathrm{d}t}\mathrm{Ent}(X_t)$ for all
$t > 0$. -/
theorem abelianWalk_universal_idi (μ : Measure G) [IsProbabilityMeasure μ]
    {t : ℝ} (ht : 0 < t) :
    varentropy (abelianWalkPoissLaw μ t) ≤
      psiIDI μ t * deriv (fun τ ↦ shannonEntropy (abelianWalkPoissLaw μ τ)) t := by
  let μt := abelianWalkPoissLaw μ t
  have h_deriv := abelianWalk_entropy_hasDerivAt μ ht
  rw [h_deriv.deriv]
  have h_proj := abelianWalk_local_poincare μ ht (fun g : G ↦ - Real.log (μt.real {g}))
  refine h_proj.trans (mul_le_mul_of_nonneg_left ?_ (psiIDI_pos μ ht).le)
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  by_cases hs : s ∈ measureSupport μ
  · have h_rew : (∑ g : G, μ.real {s} * phiWeight (μt.real {g}) (μt.real {g + s}) *
          (- Real.log (μt.real {g + s}) - (- Real.log (μt.real {g}))) ^ 2) =
        μ.real {s} * ∑ g : G, (μt.real {g + s} - μt.real {g} -
          μt.real {g} * Real.log (μt.real {g + s} / μt.real {g})) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      by_cases hg : 0 < μt.real {g}
      · have hgs : 0 < μt.real {g + s} :=
          (abelianWalkPoissLaw_real_singleton_pos_add_iff (μ := μ) ht hs).mpr hg
        by_cases heq : μt.real {g + s} = μt.real {g}
        · rw [heq]; simp
        · have h_ne_one : μt.real {g + s} / μt.real {g} ≠ 1 :=
            mt (div_eq_one_iff_eq hg.ne').mp heq
          have h_log_ne : Real.log (μt.real {g + s} / μt.real {g}) ≠ 0 := by
            rw [ne_eq, Real.log_eq_zero]
            push Not
            exact ⟨(div_pos hgs hg).ne', h_ne_one,
              (lt_trans (by norm_num : (-1 : ℝ) < 0) (div_pos hgs hg)).ne'⟩
          rw [phiWeight_apply hg.ne', phi_def]
          split_ifs
          · exact False.elim (h_ne_one ‹_›)
          · have h_diff_log : - Real.log (μt.real {g + s}) - (- Real.log (μt.real {g})) =
                - Real.log (μt.real {g + s} / μt.real {g}) := by
              rw [Real.log_div hgs.ne' hg.ne']
              ring
            rw [h_diff_log, neg_sq]
            field_simp [hg.ne', h_log_ne]
      · have hg0 : μt.real {g} = 0 := le_antisymm (not_lt.mp hg) measureReal_nonneg
        have hgs0 : μt.real {g + s} = 0 := by
          by_contra hpos
          have hpos' : 0 < μt.real {g + s} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hpos)
          exact hg ((abelianWalkPoissLaw_real_singleton_pos_add_iff (μ := μ) ht hs).mp hpos')
        simp [hg0, hgs0]
    exact h_rew.le
  · rw [mem_measureSupport] at hs
    have hμ0 : μ.real {s} = 0 := le_antisymm (not_lt.mp hs) measureReal_nonneg
    simp [hμ0]

end AbelianWalk

end Papers.arxiv_2611_23180
