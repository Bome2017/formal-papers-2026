module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Poojan Shah, "Noisy k-means++ is Not too
   Noisy", arXiv:2608.02318, https://arxiv.org/abs/2608.02318. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_02318.AdaptiveAdversary
public import Papers.arxiv_2608_02318.SimplexInstance

import CslibFrontier.Probability.PMF.Expect
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Linear Noise Lower Bound (Section 5.1, Lemmas 5.3–5.5 & Theorem 5.1)

Formalization of the $\varepsilon$-noisy lower-bound adversary, dynamic programming recurrence,
waste bounds, and asymptotic ratio lower bound of Section 5.1 of Poojan Shah,
*"Noisy $k$-means++ is Not too Noisy"* (`arXiv:2608.02318`).

## Main definitions

- `linearLowerAdversary`: valid $\varepsilon$-noisy `AdaptiveAdversary` multiplying the covered
  sampling mass by $1 + \sigma$ (`main.tex:1080-1093`).
- `wasteProb`, `dpCost`, `dpWaste`, `tailExpectedCost`: dynamic programming tables $w[h, t]$,
  $F_\sigma[h, t]$, and expected waste $\mathbf{E}_\sigma[I]$ (`main.tex:1104-1166`).
- `wasteRoundScale`, `wasteScale`: per-round scale $b[t]$ and total scale $B$ (`main.tex:1171,
  1189`).

## Main results

- `dpCost_recurrence`, `dpCost_terminal`, `linearLowerAdversary_expectedCost_eq_dpCost`:
  **Lemma 5.3 (`lem:dp-recurrence`, `main.tex:1106-1160`)**.
- `dpCost_eq_waste_relation`: **Lemma 5.4 (`lem:cost-waste-relation`, `main.tex:1164-1166`)**.
- `dpWaste_le`, `dpWaste_ge`: **Lemma 5.5 (`lem:upper-lower-bound`, `main.tex:1170-1193`)**.
- `linear_noise_lower_bound`: **Theorem 5.1 (`thm:linear-noise-lower-bound`,
  `main.tex:1067-1071, 1195-1203`)**.
-/

public section

namespace Papers.arxiv_2608_02318

open Filter Topology
open scoped BigOperators ENNReal

section AdversaryAndDP

/-- Exact $D^2$ probability of sampling a point from a covered cluster in state $(h, t)$
(`main.tex:1109`):
$w[h, t] = \frac{(mh - t)\delta^2}{(mh - t)\delta^2 + (k - h)m\Delta^2}$. -/
noncomputable def wasteProb (k m : ℕ) (δ Δ : ℝ) (h t : ℕ) : ℝ :=
  (((m * h : ℝ) - (t : ℝ)) * δ ^ 2) /
    ((((m * h : ℝ) - (t : ℝ)) * δ ^ 2) + (((k : ℝ) - (h : ℝ)) * (m : ℝ)) * Δ ^ 2)

/-- Dynamic programming table $F_\sigma[h, t]$ for expected final cost starting from state
$(h, t)$ (`main.tex:1106-1112`). -/
noncomputable def dpCostAux (k m : ℕ) (δ Δ σ : ℝ) : ℕ → ℕ → ℝ
  | 0, h => (((h * m : ℝ) - (k : ℝ)) * δ ^ 2) + (((k : ℝ) - (h : ℝ)) * (m : ℝ)) * Δ ^ 2
  | rem + 1, h =>
    let t := k - (rem + 1)
    let p := (1 + σ) * wasteProb k m δ Δ h t
    p * dpCostAux k m δ Δ σ rem h + (1 - p) * dpCostAux k m δ Δ σ rem (h + 1)

/-- Expected final $k$-means cost $F_\sigma[h, t]$ in the dynamic program of Lemma 5.3
(`lem:dp-recurrence`, `main.tex:1106-1112`). -/
noncomputable def dpCost (k m : ℕ) (δ Δ σ : ℝ) (h t : ℕ) : ℝ :=
  dpCostAux k m δ Δ σ (k - t) h

/-- Auxiliary dynamic program for the expected total number of wasted rounds $\mathbf{E}_\sigma[I]$
starting from state $(h, t)$ (`main.tex:1162-1166`). -/
noncomputable def dpWasteAux (k m : ℕ) (δ Δ σ : ℝ) : ℕ → ℕ → ℝ
  | 0, h => (k : ℝ) - (h : ℝ)
  | rem + 1, h =>
    let t := k - (rem + 1)
    let p := (1 + σ) * wasteProb k m δ Δ h t
    p * dpWasteAux k m δ Δ σ rem h + (1 - p) * dpWasteAux k m δ Δ σ rem (h + 1)

/-- Expected total number of wasted rounds $\mathbf{E}_\sigma[I \mid \text{state } (h, t)]$
(`main.tex:1162-1166`). -/
noncomputable def dpWaste (k m : ℕ) (δ Δ σ : ℝ) (h t : ℕ) : ℝ :=
  dpWasteAux k m δ Δ σ (k - t) h

/-- **Lemma 5.3, recurrence (`lem:dp-recurrence`, `main.tex:1108`)**:
$F_\sigma[h, t] = (1+\sigma) w[h, t] F_\sigma[h, t+1] + (1 - (1+\sigma) w[h, t]) F_\sigma[h+1, t+1]$
for every $t < k$. -/
theorem dpCost_recurrence (k m : ℕ) (δ Δ σ : ℝ) {h t : ℕ} (htk : t < k) :
    dpCost k m δ Δ σ h t =
      (1 + σ) * wasteProb k m δ Δ h t * dpCost k m δ Δ σ h (t + 1) +
        (1 - (1 + σ) * wasteProb k m δ Δ h t) * dpCost k m δ Δ σ (h + 1) (t + 1) := by
  unfold dpCost
  have hsub : k - t = (k - (t + 1)) + 1 := by omega
  have ht_eq : k - ((k - (t + 1)) + 1) = t := by omega
  rw [hsub, dpCostAux, ht_eq]

/-- **Lemma 5.3, terminal condition (`lem:dp-recurrence`, `main.tex:1111`)**:
$F_\sigma[h, k] = (hm - k)\delta^2 + (k - h)m\Delta^2$. -/
theorem dpCost_terminal (k m : ℕ) (δ Δ σ : ℝ) (h : ℕ) :
    dpCost k m δ Δ σ h k =
      (((h * m : ℝ) - (k : ℝ)) * δ ^ 2) + (((k : ℝ) - (h : ℝ)) * (m : ℝ)) * Δ ^ 2 := by
  simp [dpCost, dpCostAux]

theorem dpWaste_recurrence (k m : ℕ) (δ Δ σ : ℝ) {h t : ℕ} (htk : t < k) :
    dpWaste k m δ Δ σ h t =
      (1 + σ) * wasteProb k m δ Δ h t * dpWaste k m δ Δ σ h (t + 1) +
        (1 - (1 + σ) * wasteProb k m δ Δ h t) * dpWaste k m δ Δ σ (h + 1) (t + 1) := by
  unfold dpWaste
  have hsub : k - t = (k - (t + 1)) + 1 := by omega
  have ht_eq : k - ((k - (t + 1)) + 1) = t := by omega
  rw [hsub, dpWasteAux, ht_eq]

theorem dpWaste_terminal (k m : ℕ) (δ Δ σ : ℝ) (h : ℕ) :
    dpWaste k m δ Δ σ h k = (k : ℝ) - (h : ℝ) := by
  simp [dpWaste, dpWasteAux]

/-- **Lemma 5.4 (`lem:cost-waste-relation`, `main.tex:1164-1166`)**:
For every state $(h, t)$ (and in particular $(1, 1)$),
$F_\sigma[h, t] = k(m - 1)\delta^2 + m(\Delta^2 - \delta^2)\,\mathbf{E}_\sigma[I \mid (h, t)]$. -/
theorem dpCost_eq_waste_relation_general (k m : ℕ) (δ Δ σ : ℝ) (h t : ℕ) :
    dpCost k m δ Δ σ h t =
      (k : ℝ) * ((m : ℝ) - 1) * δ ^ 2 + (m : ℝ) * (Δ ^ 2 - δ ^ 2) * dpWaste k m δ Δ σ h t := by
  unfold dpCost dpWaste
  generalize k - t = rem
  induction rem generalizing h with
  | zero =>
    simp only [dpCostAux, dpWasteAux]
    ring
  | succ r ih =>
    simp only [dpCostAux, dpWasteAux, ih h, ih (h + 1)]
    ring

/-- **Lemma 5.4 (`lem:cost-waste-relation`, `main.tex:1165`)**:
$F_\sigma[1, 1] = k(m - 1)\delta^2 + m(\Delta^2 - \delta^2)\,\mathbf{E}_\sigma[I]$. -/
theorem dpCost_eq_waste_relation (k m : ℕ) (δ Δ σ : ℝ) :
    dpCost k m δ Δ σ 1 1 =
      (k : ℝ) * ((m : ℝ) - 1) * δ ^ 2 + (m : ℝ) * (Δ ^ 2 - δ ^ 2) * dpWaste k m δ Δ σ 1 1 :=
  dpCost_eq_waste_relation_general k m δ Δ σ 1 1

/-- Explicit $\varepsilon$-noisy adversary on `simplexDataset k m δ Δ` multiplying covered sampling
mass by $1 + \sigma$ (`0 ≤ σ ≤ ε`, valid whenever $\Delta^2 / \delta^2 \ge 2k$,
`main.tex:1080-1093`). Taking `σ = 0` yields exact $D^2$-sampling; taking `σ = ε` yields the
lower-bound adversary. -/
noncomputable def linearLowerAdversary {k m : ℕ} {δ Δ σ ε : ℝ}
    (hk : 2 ≤ k) (hm : 2 ≤ m) (hδ : 0 < δ) (hΔ0 : 0 < Δ)
    (hsep : 2 * (k : ℝ) * δ ^ 2 ≤ Δ ^ 2)
    (hσ0 : 0 ≤ σ) (hσε : σ ≤ ε) (hε1 : ε < 1) :
    AdaptiveAdversary (simplexDataset k m δ Δ) k ε := by
  classical
  have hΔ : δ < Δ := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  have hXcard : (simplexDataset k m δ Δ).card = k * m := simplexDataset_card hδ hΔ
  have hXne : (simplexDataset k m δ Δ).Nonempty :=
    Finset.card_pos.mp (by rw [hXcard]; nlinarith)
  have _ : Nonempty (simplexDataset k m δ Δ) := ⟨⟨hXne.choose, hXne.choose_spec⟩⟩
  have hkk : k ≤ (simplexDataset k m δ Δ).card := by
    rw [hXcard]; exact Nat.le_mul_of_pos_right k (by omega)
  let X := simplexDataset k m δ Δ
  -- Helper showing for any intermediate center set `C` (`1 ≤ |C| < k`), `p(H) ≤ 1 / 2`.
  have hpH_le_half : ∀ (C : Finset (EuclideanSpace ℝ (Fin (k * m + k)))),
      C.Nonempty → C ⊆ X → C.card < k →
      let pH := ∑ x ∈ simplexHitPoints k m δ Δ C, d2Prob X C x
      0 ≤ pH ∧ pH ≤ 1 / 2 ∧ 0 < kmeansCost X C ∧
      pH = kmeansCost (simplexHitPoints k m δ Δ C) C / kmeansCost X C := by
    intro C hCne hCsub hClt
    have hcost_pos : 0 < kmeansCost X C :=
      kmeansCost_pos_of_card_lt hCne (lt_of_lt_of_le hClt hkk)
    have hH_sub : simplexHitPoints k m δ Δ C ⊆ X := simplexHitPoints_subset_dataset k m δ Δ C
    have hpH_eq : ∑ x ∈ simplexHitPoints k m δ Δ C, d2Prob X C x =
        kmeansCost (simplexHitPoints k m δ Δ C) C / kmeansCost X C := by
      rw [kmeansCost_eq_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun x hx ↦ d2Prob_of_mem (hH_sub hx)
    obtain ⟨hHcost, hUcost⟩ := simplex_hit_unhit_costs hδ hΔ hCne hCsub
    have hh_le_C : hitClusterCount k m δ Δ C ≤ C.card := hitClusterCount_le_card hδ hΔ C
    have hh_lt_k : hitClusterCount k m δ Δ C < k := lt_of_le_of_lt hh_le_C hClt
    have hH_le : kmeansCost (simplexHitPoints k m δ Δ C) C ≤ (k : ℝ) * (m : ℝ) * δ ^ 2 := by
      rw [hHcost]
      have hhk : (hitClusterCount k m δ Δ C : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast le_of_lt hh_lt_k
      have hCnn : (0 : ℝ) ≤ (C.card : ℝ) := Nat.cast_nonneg _
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
      have h1 : (m : ℝ) * (hitClusterCount k m δ Δ C : ℝ) - (C.card : ℝ) ≤ (k : ℝ) * (m : ℝ) := by
        nlinarith
      exact mul_le_mul_of_nonneg_right h1 (sq_nonneg δ)
    have hU_ge : (m : ℝ) * Δ ^ 2 ≤ kmeansCost (simplexUnhitPoints k m δ Δ C) C := by
      rw [hUcost]
      have h1 : (1 : ℝ) ≤ (k : ℝ) - (hitClusterCount k m δ Δ C : ℝ) := by
        have : hitClusterCount k m δ Δ C + 1 ≤ k := hh_lt_k
        have : (hitClusterCount k m δ Δ C : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast this
        linarith
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
      have h2 : (m : ℝ) ≤ ((k : ℝ) - (hitClusterCount k m δ Δ C : ℝ)) * (m : ℝ) := by nlinarith
      exact mul_le_mul_of_nonneg_right h2 (sq_nonneg Δ)
    have hX_ge_U : kmeansCost (simplexUnhitPoints k m δ Δ C) C ≤ kmeansCost X C := by
      rw [simplex_kmeansCost_eq hδ hΔ hCne hCsub, ← hHcost, ← hUcost]
      linarith [kmeansCost_nonneg (simplexHitPoints k m δ Δ C) C]
    have hpH_le : kmeansCost (simplexHitPoints k m δ Δ C) C / kmeansCost X C ≤ 1 / 2 := by
      rw [div_le_iff₀ hcost_pos]
      have h1 : (k : ℝ) * (m : ℝ) * δ ^ 2 ≤ (1 / 2 : ℝ) * ((m : ℝ) * Δ ^ 2) := by
        have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
        nlinarith [hsep]
      linarith
    refine ⟨by rw [hpH_eq]; exact div_nonneg (kmeansCost_nonneg _ _) (le_of_lt hcost_pos),
      by rw [hpH_eq]; exact hpH_le, hcost_pos, hpH_eq⟩
  let qVal : (j : ℕ) → (1 ≤ j) → (j < k) → (Fin j → X) → X → ℝ :=
    fun j _ _ hist x ↦
      let C := Finset.univ.image fun i : Fin j ↦ (hist i).1
      let pH := ∑ y ∈ simplexHitPoints k m δ Δ C, d2Prob X C y
      if x.1 ∈ simplexHitPoints k m δ Δ C then
        (1 + σ) * d2Prob X C x.1
      else
        (1 - σ * (pH / (1 - pH))) * d2Prob X C x.1
  have hC_props : ∀ j (hj1 : 1 ≤ j) (hjk : j < k) (hist : Fin j → X),
      let C := Finset.univ.image fun i : Fin j ↦ (hist i).1
      C.Nonempty ∧ C ⊆ X ∧ C.card < k := fun j hj1 hjk hist ↦ by
    refine ⟨⟨(hist ⟨0, hj1⟩).1, Finset.mem_image.mpr ⟨⟨0, hj1⟩, Finset.mem_univ _, rfl⟩⟩, ?_, ?_⟩
    · intro y hy
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
      exact (hist i).2
    · exact lt_of_le_of_lt (le_trans Finset.card_image_le (by simp)) hjk
  have hqVal_bounds : ∀ j (hj1 : 1 ≤ j) (hjk : j < k) (hist : Fin j → X) (x : X),
      let C := Finset.univ.image fun i : Fin j ↦ (hist i).1
      (1 - ε) * d2Prob X C x.1 ≤ qVal j hj1 hjk hist x ∧
      qVal j hj1 hjk hist x ≤ (1 + ε) * d2Prob X C x.1 := by
    intro j hj1 hjk hist x
    obtain ⟨hCne, hCsub, hClt⟩ := hC_props j hj1 hjk hist
    set C := Finset.univ.image fun i : Fin j ↦ (hist i).1
    obtain ⟨hpH0, hpH_half, _, _⟩ := hpH_le_half C hCne hCsub hClt
    set pH := ∑ y ∈ simplexHitPoints k m δ Δ C, d2Prob X C y
    have hfrac_le1 : pH / (1 - pH) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    have hfrac_nn : 0 ≤ pH / (1 - pH) := div_nonneg hpH0 (by linarith)
    have hd_nn : 0 ≤ d2Prob X C x.1 := d2Prob_nonneg X C x.1
    have hqVal_eq : qVal j hj1 hjk hist x =
        if x.1 ∈ simplexHitPoints k m δ Δ C then (1 + σ) * d2Prob X C x.1
        else (1 - σ * (pH / (1 - pH))) * d2Prob X C x.1 := rfl
    rw [hqVal_eq]
    by_cases hxH : x.1 ∈ simplexHitPoints k m δ Δ C
    · simp only [hxH, ↓reduceIte]
      constructor <;> nlinarith
    · simp only [hxH, ↓reduceIte]
      have hcoeff_lo : 1 - ε ≤ 1 - σ * (pH / (1 - pH)) := by nlinarith
      have hcoeff_hi : 1 - σ * (pH / (1 - pH)) ≤ 1 + ε := by nlinarith
      constructor <;> nlinarith
  have hqVal_nn : ∀ j (hj1 : 1 ≤ j) (hjk : j < k) (hist : Fin j → X) (x : X),
      0 ≤ qVal j hj1 hjk hist x := fun j hj1 hjk hist x ↦
    le_trans (mul_nonneg (by linarith) (d2Prob_nonneg _ _ _))
      (hqVal_bounds j hj1 hjk hist x).1
  have hqVal_sum : ∀ j (hj1 : 1 ≤ j) (hjk : j < k) (hist : Fin j → X),
      ∑ x : X, qVal j hj1 hjk hist x = 1 := by
    intro j hj1 hjk hist
    obtain ⟨hCne, hCsub, hClt⟩ := hC_props j hj1 hjk hist
    set C := Finset.univ.image fun i : Fin j ↦ (hist i).1
    obtain ⟨hpH0, hpH_half, hcost_pos, _⟩ := hpH_le_half C hCne hCsub hClt
    set H := simplexHitPoints k m δ Δ C
    set pH := ∑ y ∈ H, d2Prob X C y
    have hH_sub : H ⊆ X := simplexHitPoints_subset_dataset k m δ Δ C
    rw [Finset.sum_coe_sort X (fun x ↦ if x ∈ H then (1 + σ) * d2Prob X C x
      else (1 - σ * (pH / (1 - pH))) * d2Prob X C x)]
    rw [← Finset.sum_sdiff hH_sub, add_comm]
    have hsumH : ∑ x ∈ H, (if x ∈ H then (1 + σ) * d2Prob X C x
        else (1 - σ * (pH / (1 - pH))) * d2Prob X C x) = (1 + σ) * pH := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x hx ↦ by simp [hx]
    have hsumU : ∑ x ∈ X \ H, (if x ∈ H then (1 + σ) * d2Prob X C x
        else (1 - σ * (pH / (1 - pH))) * d2Prob X C x) =
        (1 - σ * (pH / (1 - pH))) * (1 - pH) := by
      have htot : ∑ x ∈ X \ H, d2Prob X C x = 1 - pH := by
        have h1 := sum_d2Prob hcost_pos
        have h2 := Finset.sum_sdiff hH_sub (f := d2Prob X C)
        linarith
      rw [← htot, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hnot := (Finset.mem_sdiff.mp hx).2
      simp [hnot]
    rw [hsumH, hsumU]
    have hne : 1 - pH ≠ 0 := by linarith
    field_simp [hne]
    ring
  refine
    { hX := hXne
      hk1 := by omega
      hkk := hkk
      hε0 := le_trans hσ0 hσε
      hε1 := hε1
      qFirst := Cslib.Probability.PMF.uniformOfFintype X
      qStep := fun j hj1 hjk hist ↦
        PMF.ofFintype (fun x : X ↦ ENNReal.ofReal (qVal j hj1 hjk hist x)) (by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hqVal_nn j hj1 hjk hist x),
            hqVal_sum j hj1 hjk hist, ENNReal.ofReal_one])
      hqFirst := fun x ↦ by
        rw [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
          ENNReal.toReal_natCast, Fintype.card_coe]
        have hnn : 0 ≤ (X.card : ℝ)⁻¹ := by positivity
        constructor <;> nlinarith
      hqStep := fun j hj1 hjk hist x ↦ by
        simp only [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hqVal_nn j hj1 hjk hist x)]
        exact hqVal_bounds j hj1 hjk hist x }

/-- Exact conditional expected final cost starting from a prefix `hist : Fin t → X` for any
discrete `AdaptiveAdversary`. -/
noncomputable def tailExpectedCost {d k : ℕ} {X : Finset (EuclideanSpace ℝ (Fin d))} {ε : ℝ}
    (adv : AdaptiveAdversary X k ε) :
    (rem : ℕ) → (hrem : rem ≤ k) → (Fin (k - rem) → X) → ℝ
  | 0, _, hist => kmeansCost X (Finset.univ.image fun i ↦ (hist i).1)
  | rem + 1, hrem, hist =>
    let t := k - (rem + 1)
    have ht : t < k := by omega
    have hsucc : k - rem = t + 1 := by omega
    ∑ x : X, (adv.stepDist t ht hist x).toReal *
      tailExpectedCost adv rem (Nat.le_of_succ_le hrem)
        (fun i : Fin (k - rem) ↦ Fin.snoc (α := fun _ ↦ X) hist x ⟨i.1, by omega⟩)

/-- Bridge identity: `adv.expectedCost` equals the expectation over round-`t` prefixes of
`tailExpectedCost`. -/
theorem expectedCost_eq_sum_tailExpectedCost {d k : ℕ} {X : Finset (EuclideanSpace ℝ (Fin d))}
    {ε : ℝ} (adv : AdaptiveAdversary X k ε) :
    ∀ (rem : ℕ) (hrem : rem ≤ k),
      adv.expectedCost =
        ∑ hist : Fin (k - rem) → X,
          (adv.runPrefixPMF (k - rem) (Nat.sub_le k rem) hist).toReal *
            tailExpectedCost adv rem hrem hist := by
  intro rem
  induction rem with
  | zero =>
    intro _
    simp only [Nat.sub_zero, tailExpectedCost]
    rw [AdaptiveAdversary.expectedCost_eq_sum, AdaptiveAdversary.runPMF_eq]
  | succ r ih =>
    intro hrem
    rw [ih (Nat.le_of_succ_le hrem)]
    have hsucc : k - r = (k - (r + 1)) + 1 := by omega
    have hlt : k - (r + 1) < k := by omega
    -- Reindex `Fin (k - r) → X` along `hsucc : k - r = (k - (r + 1)) + 1`.
    let e : (Fin ((k - (r + 1)) + 1) → X) ≃ (Fin (k - r) → X) :=
      Equiv.arrowCongr (finCongr hsucc.symm) (Equiv.refl X)
    have hrun_eq : ∀ seq : Fin ((k - (r + 1)) + 1) → X,
        adv.runPrefixPMF (k - r) (Nat.sub_le k r) (e seq) =
          adv.runPrefixPMF ((k - (r + 1)) + 1) (Nat.succ_le_of_lt hlt) seq := fun seq ↦ by
      have : ∀ (n₁ n₂ : ℕ) (h1 : n₁ ≤ k) (h2 : n₂ ≤ k) (heq : n₁ = n₂) (s : Fin n₂ → X),
          adv.runPrefixPMF n₁ h1 (Equiv.arrowCongr (finCongr heq.symm) (Equiv.refl X) s) =
            adv.runPrefixPMF n₂ h2 s := by
        intro n₁ n₂ h1 h2 heq s
        subst heq; rfl
      exact this (k - r) ((k - (r + 1)) + 1) (Nat.sub_le k r) (Nat.succ_le_of_lt hlt) hsucc seq
    rw [← Equiv.sum_comp e]
    simp_rw [hrun_eq]
    rw [AdaptiveAdversary.runPrefixPMF_succ, Cslib.Probability.PMF.sum_bind_mul]
    refine Finset.sum_congr rfl fun hist _ ↦ ?_
    congr 1
    rw [Cslib.Probability.PMF.sum_map_mul]
    simp only [tailExpectedCost]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    congr 2

/-- **Lemma 5.3 (`lem:dp-recurrence`, `main.tex:1104-1160`)**:
For every $1 \le t \le k$ and every injective prefix `hist : Fin t → X` hitting $h$ clusters,
the conditional expected final cost `tailExpectedCost` of `linearLowerAdversary` equals
$F_\sigma[h, t]$, and consequently the unconditional expected final cost equals $F_\sigma[1, 1]$. -/
theorem tailExpectedCost_linearLowerAdversary_eq_dpCost {k m : ℕ} {δ Δ σ ε : ℝ}
    (hk : 2 ≤ k) (hm : 2 ≤ m) (hδ : 0 < δ) (hΔ0 : 0 < Δ)
    (hsep : 2 * (k : ℝ) * δ ^ 2 ≤ Δ ^ 2)
    (hσ0 : 0 ≤ σ) (hσε : σ ≤ ε) (hε1 : ε < 1) :
    ∀ (rem : ℕ) (hrem : rem < k) (hist : Fin (k - rem) → simplexDataset k m δ Δ),
      Function.Injective hist →
      tailExpectedCost (linearLowerAdversary hk hm hδ hΔ0 hsep hσ0 hσε hε1) rem (le_of_lt hrem)
        hist =
        dpCost k m δ Δ σ (hitClusterCount k m δ Δ (Finset.univ.image fun i ↦ (hist i).1))
          (k - rem) := by
  classical
  have hΔ : δ < Δ := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  let X := simplexDataset k m δ Δ
  let adv := linearLowerAdversary hk hm hδ hΔ0 hsep hσ0 hσε hε1
  intro rem
  induction rem with
  | zero =>
    intro _ hist hinj
    simp only [Nat.sub_zero, tailExpectedCost, dpCost_terminal]
    set C := Finset.univ.image fun i : Fin (k - 0) ↦ (hist i).1
    have hCcard : C.card = k := by
      dsimp only [C]
      rw [Finset.card_image_of_injective _ (fun a b h ↦ hinj (Subtype.ext h)),
        Finset.card_univ, Fintype.card_fin, Nat.sub_zero]
    have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
    have hCsub : C ⊆ X := by
      intro y hy; obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy; exact (hist i).2
    have hCeq : (Finset.univ.image fun i : Fin k ↦ (hist i).1) = C := by rfl
    rw [hCeq, simplex_kmeansCost_eq hδ hΔ hCne hCsub, hCcard]
    ring
  | succ r ih =>
    intro hrem hist hinj
    let t := k - (r + 1)
    have ht1 : 1 ≤ t := by omega
    have htk : t < k := by omega
    have hkr : k - r = t + 1 := by omega
    set C := Finset.univ.image fun i : Fin t ↦ (hist i).1
    set h := hitClusterCount k m δ Δ C
    have hCcard : C.card = t := by
      rw [Finset.card_image_of_injective _ (fun a b h' ↦ hinj (Subtype.ext h')),
        Finset.card_univ, Fintype.card_fin]
    have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
    have hCsub : C ⊆ X := by
      intro y hy; obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy; exact (hist i).2
    have hcost_pos : 0 < kmeansCost X C := by
      have hXcard : X.card = k * m := simplexDataset_card hδ hΔ
      exact kmeansCost_pos_of_card_lt hCne (by rw [hCcard, hXcard]; nlinarith)
    have hH_sub : simplexHitPoints k m δ Δ C ⊆ X := simplexHitPoints_subset_dataset k m δ Δ C
    have hpH_eq : ∑ y ∈ simplexHitPoints k m δ Δ C, d2Prob X C y = wasteProb k m δ Δ h t := by
      have h1 : ∑ y ∈ simplexHitPoints k m δ Δ C, d2Prob X C y =
          kmeansCost (simplexHitPoints k m δ Δ C) C / kmeansCost X C := by
        rw [kmeansCost_eq_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun y hy ↦ d2Prob_of_mem (hH_sub hy)
      rw [h1, simplex_kmeansCost_eq hδ hΔ hCne hCsub,
        (simplex_hit_unhit_costs hδ hΔ hCne hCsub).1, hCcard]
      rfl
    -- Step probability of `x` under `adv.stepDist t htk hist`:
    have hstep_val : ∀ x : X, (adv.stepDist t htk hist x).toReal =
        if x.1 ∈ simplexHitPoints k m δ Δ C then (1 + σ) * d2Prob X C x.1
        else (1 - σ * (wasteProb k m δ Δ h t / (1 - wasteProb k m δ Δ h t))) *
          d2Prob X C x.1 := fun x ↦ by
      have hne0 : t ≠ 0 := by omega
      have hsd : adv.stepDist t htk hist x = adv.qStep t ht1 htk hist x := by
        rw [AdaptiveAdversary.stepDist_of_ne_zero adv hne0 htk hist]
      rw [hsd]
      have hw_nn : 0 ≤ wasteProb k m δ Δ h t := by
        rw [← hpH_eq]
        exact Finset.sum_nonneg fun y _ ↦ d2Prob_nonneg X C y
      have hw_half : wasteProb k m δ Δ h t ≤ 1 / 2 := by
        rw [← hpH_eq]
        have h1 : ∑ y ∈ simplexHitPoints k m δ Δ C, d2Prob X C y =
            kmeansCost (simplexHitPoints k m δ Δ C) C / kmeansCost X C := by
          rw [kmeansCost_eq_sum, Finset.sum_div]
          exact Finset.sum_congr rfl fun y hy ↦ d2Prob_of_mem (hH_sub hy)
        rw [h1, div_le_iff₀ hcost_pos]
        obtain ⟨hHc, hUc⟩ := simplex_hit_unhit_costs hδ hΔ hCne hCsub
        have hh_lt : h < k := lt_of_le_of_lt (hitClusterCount_le_card hδ hΔ C) (by omega)
        have hH_le : kmeansCost (simplexHitPoints k m δ Δ C) C ≤ (k : ℝ) * (m : ℝ) * δ ^ 2 := by
          rw [hHc, hCcard]
          have hhk : (h : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_of_lt hh_lt
          have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg _
          have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
          have hle1 : (m : ℝ) * (h : ℝ) - (t : ℝ) ≤ (k : ℝ) * (m : ℝ) := by nlinarith
          exact mul_le_mul_of_nonneg_right hle1 (sq_nonneg δ)
        have hU_ge : (m : ℝ) * Δ ^ 2 ≤ kmeansCost (simplexUnhitPoints k m δ Δ C) C := by
          rw [hUc]
          have h1' : (1 : ℝ) ≤ (k : ℝ) - (h : ℝ) := by
            have : h + 1 ≤ k := hh_lt
            have : (h : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast this
            linarith
          have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
          have hle2 : (m : ℝ) ≤ ((k : ℝ) - (h : ℝ)) * (m : ℝ) := by nlinarith
          exact mul_le_mul_of_nonneg_right hle2 (sq_nonneg Δ)
        have hX_ge : kmeansCost (simplexUnhitPoints k m δ Δ C) C ≤ kmeansCost X C := by
          rw [simplex_kmeansCost_eq hδ hΔ hCne hCsub, ← hHc, ← hUc]
          linarith [kmeansCost_nonneg (simplexHitPoints k m δ Δ C) C]
        have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
        have h2' : (k : ℝ) * (m : ℝ) * δ ^ 2 ≤ (1 / 2 : ℝ) * ((m : ℝ) * Δ ^ 2) := by
          nlinarith [hsep]
        linarith
      have hnn : 0 ≤ if x.1 ∈ simplexHitPoints k m δ Δ C then (1 + σ) * d2Prob X C x.1
          else (1 - σ * (wasteProb k m δ Δ h t / (1 - wasteProb k m δ Δ h t))) *
            d2Prob X C x.1 := by
        have hd_nn := d2Prob_nonneg X C x.1
        split_ifs
        · exact mul_nonneg (by linarith) hd_nn
        · have hfrac : wasteProb k m δ Δ h t / (1 - wasteProb k m δ Δ h t) ≤ 1 := by
            rw [div_le_one (by linarith)]; linarith
          have hcoeff : 0 ≤ 1 - σ * (wasteProb k m δ Δ h t / (1 - wasteProb k m δ Δ h t)) := by
            nlinarith
          exact mul_nonneg hcoeff hd_nn
      change (ENNReal.ofReal (if x.1 ∈ simplexHitPoints k m δ Δ C then (1 + σ) * d2Prob X C x.1
        else (1 - σ * ((∑ y ∈ simplexHitPoints k m δ Δ C, d2Prob X C y) /
          (1 - ∑ y ∈ simplexHitPoints k m δ Δ C, d2Prob X C y))) * d2Prob X C x.1)).toReal = _
      rw [hpH_eq, ENNReal.toReal_ofReal hnn]
    -- Whenever `x.1 ∉ C`, appending `x` keeps `hist` injective and updates `hitClusterCount`.
    have hsnoc_inj : ∀ x : X, x.1 ∉ C →
        Function.Injective
          (fun i : Fin (k - r) ↦ Fin.snoc (α := fun _ ↦ X) hist x ⟨i.1, by omega⟩) := by
      intro x hxC i₁ i₂ heq
      dsimp only at heq
      by_cases h1 : i₁.1 < t <;> by_cases h2 : i₂.1 < t
      · have he1 : Fin.snoc (α := fun _ ↦ X) hist x ⟨i₁.1, by omega⟩ = hist ⟨i₁.1, h1⟩ :=
          Fin.snoc_castSucc (α := fun _ ↦ X) x hist ⟨i₁.1, h1⟩
        have he2 : Fin.snoc (α := fun _ ↦ X) hist x ⟨i₂.1, by omega⟩ = hist ⟨i₂.1, h2⟩ :=
          Fin.snoc_castSucc (α := fun _ ↦ X) x hist ⟨i₂.1, h2⟩
        rw [he1, he2] at heq
        exact Fin.ext (by simpa using congrArg Fin.val (hinj heq))
      · exfalso
        have hi2 : i₂.1 = t := by omega
        have he1 : Fin.snoc (α := fun _ ↦ X) hist x ⟨i₁.1, by omega⟩ = hist ⟨i₁.1, h1⟩ :=
          Fin.snoc_castSucc (α := fun _ ↦ X) x hist ⟨i₁.1, h1⟩
        have he2 : Fin.snoc (α := fun _ ↦ X) hist x ⟨i₂.1, by omega⟩ = x := by
          have : (⟨i₂.1, by omega⟩ : Fin (t + 1)) = Fin.last t := Fin.ext hi2
          rw [this]; exact Fin.snoc_last (α := fun _ ↦ X) x hist
        rw [he1, he2] at heq
        exact hxC (Finset.mem_image.mpr ⟨⟨i₁.1, h1⟩, Finset.mem_univ _, congrArg Subtype.val heq⟩)
      · exfalso
        have hi1 : i₁.1 = t := by omega
        have he1 : Fin.snoc (α := fun _ ↦ X) hist x ⟨i₁.1, by omega⟩ = x := by
          have : (⟨i₁.1, by omega⟩ : Fin (t + 1)) = Fin.last t := Fin.ext hi1
          rw [this]; exact Fin.snoc_last (α := fun _ ↦ X) x hist
        have he2 : Fin.snoc (α := fun _ ↦ X) hist x ⟨i₂.1, by omega⟩ = hist ⟨i₂.1, h2⟩ :=
          Fin.snoc_castSucc (α := fun _ ↦ X) x hist ⟨i₂.1, h2⟩
        rw [he1, he2] at heq
        exact hxC (Finset.mem_image.mpr ⟨⟨i₂.1, h2⟩, Finset.mem_univ _,
          (congrArg Subtype.val heq).symm⟩)
      · exact Fin.ext (by omega)
    have hsnoc_img : ∀ x : X,
        (Finset.univ.image fun i : Fin (k - r) ↦
          (Fin.snoc (α := fun _ ↦ X) hist x ⟨i.1, by omega⟩).1) = insert x.1 C := fun x ↦ by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, C]
      constructor
      · rintro ⟨i, rfl⟩
        by_cases hi : i.1 < t
        · right
          refine ⟨⟨i.1, hi⟩, ?_⟩
          have he := Fin.snoc_castSucc (α := fun _ ↦ X) x hist ⟨i.1, hi⟩
          exact (congrArg Subtype.val he).symm
        · left
          have hit : (⟨i.1, by omega⟩ : Fin (t + 1)) = Fin.last t :=
            Fin.ext (by simp only [Fin.val_last]; omega)
          rw [hit]
          exact congrArg Subtype.val (Fin.snoc_last (α := fun _ ↦ X) x hist)
      · rintro (rfl | ⟨i, rfl⟩)
        · refine ⟨⟨t, by omega⟩, ?_⟩
          have hit : (⟨t, by omega⟩ : Fin (t + 1)) = Fin.last t := Fin.ext rfl
          rw [hit]
          exact congrArg Subtype.val (Fin.snoc_last (α := fun _ ↦ X) x hist)
        · refine ⟨⟨i.1, by omega⟩, ?_⟩
          exact congrArg Subtype.val (Fin.snoc_castSucc (α := fun _ ↦ X) x hist i)
    have hhit_mem : ∀ x : X, x.1 ∈ simplexHitPoints k m δ Δ C →
        hitClusterCount k m δ Δ (insert x.1 C) = h := fun x hxH ↦
      hitClusterCount_insert_of_mem_hit hδ hΔ hxH
    have hhit_not_mem : ∀ x : X, x.1 ∉ simplexHitPoints k m δ Δ C →
        hitClusterCount k m δ Δ (insert x.1 C) = h + 1 := fun x hxH ↦
      hitClusterCount_insert_of_not_mem_hit hδ hΔ x.2 hxH
    -- Now evaluate `tailExpectedCost` term by term!
    simp only [tailExpectedCost]
    have hterm : ∀ x : X,
        (adv.stepDist t htk hist x).toReal *
          tailExpectedCost adv r (le_of_lt (Nat.lt_of_succ_lt hrem))
            (fun i : Fin (k - r) ↦ Fin.snoc (α := fun _ ↦ X) hist x ⟨i.1, by omega⟩) =
        (adv.stepDist t htk hist x).toReal *
          (if x.1 ∈ simplexHitPoints k m δ Δ C then dpCost k m δ Δ σ h (t + 1)
           else dpCost k m δ Δ σ (h + 1) (t + 1)) := fun x ↦ by
      by_cases hxC : x.1 ∈ C
      · have h0 : (adv.stepDist t htk hist x).toReal = 0 := by
          rw [hstep_val x, d2Prob_of_mem x.2, pointCost_eq_zero_of_mem hxC, zero_div]
          split_ifs <;> ring
        rw [h0, zero_mul, zero_mul]
      · rw [ih (Nat.lt_of_succ_lt hrem) _ (hsnoc_inj x hxC), hsnoc_img x, hkr]
        by_cases hxH : x.1 ∈ simplexHitPoints k m δ Δ C
        · simp only [hxH, ↓reduceIte, hhit_mem x hxH]
        · simp only [hxH, ↓reduceIte, hhit_not_mem x hxH]
    rw [Finset.sum_congr rfl fun x _ ↦ hterm x]
    -- Split the sum over `X` into `H` and `X \ H`!
    have hsum_H : ∑ x : X, (if x.1 ∈ simplexHitPoints k m δ Δ C
        then (adv.stepDist t htk hist x).toReal else 0) =
        (1 + σ) * wasteProb k m δ Δ h t := by
      calc
        ∑ x : X, (if x.1 ∈ simplexHitPoints k m δ Δ C
            then (adv.stepDist t htk hist x).toReal else 0)
            = ∑ x : X, (if x.1 ∈ simplexHitPoints k m δ Δ C
                then (1 + σ) * d2Prob X C x.1 else 0) := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              by_cases hxH : x.1 ∈ simplexHitPoints k m δ Δ C
              · simp [hxH, hstep_val x]
              · simp [hxH]
        _ = ∑ y ∈ X, (if y ∈ simplexHitPoints k m δ Δ C
              then (1 + σ) * d2Prob X C y else 0) :=
              Finset.sum_coe_sort X (fun y ↦ if y ∈ simplexHitPoints k m δ Δ C
                then (1 + σ) * d2Prob X C y else 0)
        _ = ∑ y ∈ simplexHitPoints k m δ Δ C, (1 + σ) * d2Prob X C y := by
              rw [← Finset.sum_subset hH_sub]
              · exact Finset.sum_congr rfl fun y hy ↦ by simp [hy]
              · intro y _ hnot; simp [hnot]
        _ = (1 + σ) * ∑ y ∈ simplexHitPoints k m δ Δ C, d2Prob X C y := by rw [← Finset.mul_sum]
        _ = (1 + σ) * wasteProb k m δ Δ h t := by rw [hpH_eq]
    have hsum_all : ∑ x : X, (adv.stepDist t htk hist x).toReal = 1 := by
      rw [← ENNReal.toReal_sum (fun x _ ↦ PMF.apply_ne_top _ _)]
      have hts := (adv.stepDist t htk hist).tsum_coe
      rw [tsum_fintype] at hts
      rw [hts, ENNReal.toReal_one]
    have hsum_U : ∑ x : X, (if x.1 ∈ simplexHitPoints k m δ Δ C
        then (0 : ℝ) else (adv.stepDist t htk hist x).toReal) =
        1 - (1 + σ) * wasteProb k m δ Δ h t := by
      have hadd : (∑ x : X, if x.1 ∈ simplexHitPoints k m δ Δ C
            then (adv.stepDist t htk hist x).toReal else 0) +
          (∑ x : X, if x.1 ∈ simplexHitPoints k m δ Δ C
            then (0 : ℝ) else (adv.stepDist t htk hist x).toReal) =
          ∑ x : X, (adv.stepDist t htk hist x).toReal := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        split_ifs <;> ring
      linarith
    have hsplit : ∑ x : X, (adv.stepDist t htk hist x).toReal *
          (if x.1 ∈ simplexHitPoints k m δ Δ C then dpCost k m δ Δ σ h (t + 1)
           else dpCost k m δ Δ σ (h + 1) (t + 1)) =
        (∑ x : X, if x.1 ∈ simplexHitPoints k m δ Δ C
          then (adv.stepDist t htk hist x).toReal else 0) * dpCost k m δ Δ σ h (t + 1) +
        (∑ x : X, if x.1 ∈ simplexHitPoints k m δ Δ C
          then (0 : ℝ) else (adv.stepDist t htk hist x).toReal) *
          dpCost k m δ Δ σ (h + 1) (t + 1) := by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs <;> ring
    rw [hsplit, hsum_H, hsum_U, dpCost_recurrence k m δ Δ σ htk]

/-- **Lemma 5.3 (`lem:dp-recurrence`, `main.tex:1104-1160`)**:
The expected final $k$-means cost of `linearLowerAdversary` equals $F_\sigma[1, 1]$. -/
theorem linearLowerAdversary_expectedCost_eq_dpCost {k m : ℕ} {δ Δ σ ε : ℝ}
    (hk : 2 ≤ k) (hm : 2 ≤ m) (hδ : 0 < δ) (hΔ0 : 0 < Δ)
    (hsep : 2 * (k : ℝ) * δ ^ 2 ≤ Δ ^ 2)
    (hσ0 : 0 ≤ σ) (hσε : σ ≤ ε) (hε1 : ε < 1) :
    (linearLowerAdversary hk hm hδ hΔ0 hsep hσ0 hσε hε1).expectedCost =
      dpCost k m δ Δ σ 1 1 := by
  classical
  have hΔ : δ < Δ := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  let adv := linearLowerAdversary hk hm hδ hΔ0 hsep hσ0 hσε hε1
  have hrem_lt : k - 1 < k := by omega
  have hk_sub : k - (k - 1) = 1 := by omega
  rw [expectedCost_eq_sum_tailExpectedCost adv (k - 1) (le_of_lt hrem_lt)]
  have heach : ∀ hist : Fin (k - (k - 1)) → simplexDataset k m δ Δ,
      tailExpectedCost adv (k - 1) (le_of_lt hrem_lt) hist = dpCost k m δ Δ σ 1 1 := fun hist ↦ by
    have hinj : Function.Injective hist := fun i j _ ↦ Fin.ext (by omega)
    rw [tailExpectedCost_linearLowerAdversary_eq_dpCost hk hm hδ hΔ0 hsep hσ0 hσε hε1
      (k - 1) hrem_lt hist hinj]
    set x0 := (hist ⟨0, by omega⟩).1
    have hx0 : x0 ∈ simplexDataset k m δ Δ := (hist ⟨0, by omega⟩).2
    have himg : (Finset.univ.image fun i : Fin (k - (k - 1)) ↦ (hist i).1) = {x0} := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨i, rfl⟩; congr 2; exact Fin.ext (by omega)
      · rintro rfl; exact ⟨⟨0, by omega⟩, rfl⟩
    rw [himg, hitClusterCount_singleton hδ hΔ hx0, hk_sub]
  simp_rw [heach]
  rw [← Finset.sum_mul]
  have hsum1 : ∑ hist : Fin (k - (k - 1)) → simplexDataset k m δ Δ,
      (adv.runPrefixPMF (k - (k - 1)) (Nat.sub_le k (k - 1)) hist).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun h _ ↦ PMF.apply_ne_top _ _)]
    have hts := (adv.runPrefixPMF (k - (k - 1)) (Nat.sub_le k (k - 1))).tsum_coe
    rw [tsum_fintype] at hts
    rw [hts, ENNReal.toReal_one]
  rw [hsum1, one_mul]

/-- At $\sigma = 0$, `linearLowerAdversary` agrees identically with `exactD2Adversary` (exact
noiseless $k$-means++). -/
theorem linearLowerAdversary_zero_expectedCost_eq_exact {k m : ℕ} {δ Δ ε : ℝ}
    (hk : 2 ≤ k) (hm : 2 ≤ m) (hδ : 0 < δ) (hΔ0 : 0 < Δ)
    (hsep : 2 * (k : ℝ) * δ ^ 2 ≤ Δ ^ 2) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    let hΔ : δ < Δ := by
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith
    let hX : (simplexDataset k m δ Δ).Nonempty :=
      Finset.card_pos.mp (by rw [simplexDataset_card hδ hΔ]; nlinarith)
    let hkk : k ≤ (simplexDataset k m δ Δ).card := by
      rw [simplexDataset_card hδ hΔ]; exact Nat.le_mul_of_pos_right k (by omega)
    (exactD2Adversary (simplexDataset k m δ Δ) k ε hX (by omega) hkk hε0 hε1).expectedCost =
      dpCost k m δ Δ 0 1 1 := by
  have hΔ : δ < Δ := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  have hX : (simplexDataset k m δ Δ).Nonempty :=
    Finset.card_pos.mp (by rw [simplexDataset_card hδ hΔ]; nlinarith)
  have hkk : k ≤ (simplexDataset k m δ Δ).card := by
    rw [simplexDataset_card hδ hΔ]; exact Nat.le_mul_of_pos_right k (by omega)
  let adv0 := linearLowerAdversary hk hm hδ hΔ0 hsep le_rfl hε0 hε1
  let advE := exactD2Adversary (simplexDataset k m δ Δ) k ε hX (by omega) hkk hε0 hε1
  have hrun_eq : ∀ j (hj : j ≤ k), advE.runPrefixPMF j hj = adv0.runPrefixPMF j hj := by
    intro j
    induction j with
    | zero =>
      intro hj
      rw [AdaptiveAdversary.runPrefixPMF_zero, AdaptiveAdversary.runPrefixPMF_zero]
    | succ r ih =>
      intro hj
      rw [AdaptiveAdversary.runPrefixPMF_succ, AdaptiveAdversary.runPrefixPMF_succ,
        ih (Nat.le_of_succ_le hj)]
      congr 1
      funext hist
      congr 1
      ext x
      by_cases hr0 : r = 0
      · subst hr0
        have _ : Nonempty (simplexDataset k m δ Δ) := ⟨⟨hX.choose, hX.choose_spec⟩⟩
        rw [AdaptiveAdversary.stepDist_zero, AdaptiveAdversary.stepDist_zero,
          exactD2Adversary_qFirst]
        change ((simplexDataset k m δ Δ).card : ℝ≥0∞)⁻¹ =
          (Cslib.Probability.PMF.uniformOfFintype (simplexDataset k m δ Δ)) x
        rw [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_coe]
      · rw [AdaptiveAdversary.stepDist_of_ne_zero _ hr0,
          AdaptiveAdversary.stepDist_of_ne_zero _ hr0,
          exactD2Adversary_qStep_apply]
        change ENNReal.ofReal (d2Prob _ _ x.1) = ENNReal.ofReal (if _ then (1 + 0) * _
          else (1 - 0 * _) * _)
        simp
  have hexp_eq : advE.expectedCost = adv0.expectedCost := by
    rw [AdaptiveAdversary.expectedCost_eq_sum, AdaptiveAdversary.expectedCost_eq_sum,
      AdaptiveAdversary.runPMF_eq, AdaptiveAdversary.runPMF_eq, hrun_eq k le_rfl]
  exact hexp_eq.trans (linearLowerAdversary_expectedCost_eq_dpCost hk hm hδ hΔ0 hsep le_rfl hε0 hε1)

end AdversaryAndDP

section WasteBoundsAndLimit

/-- Per-round waste scale $b[t] = \frac{m - 1}{m} \frac{t}{k - t} \frac{\delta^2}{\Delta^2}$
(`main.tex:1189`). -/
noncomputable def wasteRoundScale (k m : ℕ) (δ Δ : ℝ) (t : ℕ) : ℝ :=
  (((m : ℝ) - 1) / (m : ℝ)) * ((t : ℝ) / ((k : ℝ) - (t : ℝ))) * (δ ^ 2 / Δ ^ 2)

/-- Total waste parameter $B = \frac{m - 1}{m} \frac{k \delta^2}{\Delta^2} (\mathcal{H}_k - 1)$
(`main.tex:1171`). -/
noncomputable def wasteScale (k m : ℕ) (δ Δ : ℝ) : ℝ :=
  (((m : ℝ) - 1) / (m : ℝ)) * ((k : ℝ) * δ ^ 2 / Δ ^ 2) * (harmonicNum k - 1)

/-- Combinatorial identity $\sum_{t=1}^{k-1} \frac{t}{k - t} = k (\mathcal{H}_k - 1)$
(`main.tex:1182`). -/
theorem sum_t_div_k_sub_t {k : ℕ} (hk : 1 ≤ k) :
    ∑ t ∈ Finset.Ico 1 k, ((t : ℝ) / ((k : ℝ) - (t : ℝ))) = (k : ℝ) * (harmonicNum k - 1) := by
  have hreindex : ∑ t ∈ Finset.Ico 1 k, ((t : ℝ) / ((k : ℝ) - (t : ℝ))) =
      ∑ ℓ ∈ Finset.Icc 1 (k - 1), (((k : ℝ) - (ℓ : ℝ)) / (ℓ : ℝ)) := by
    refine Finset.sum_nbij (fun t ↦ k - t) ?_ ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_Ico, Finset.mem_Icc] at ht ⊢
      omega
    · intro t₁ ht₁ t₂ ht₂ heq
      simp only [Finset.mem_coe, Finset.mem_Ico] at ht₁ ht₂
      dsimp only at heq
      omega
    · intro ℓ hℓ
      simp only [Finset.mem_coe, Finset.mem_Icc] at hℓ
      exact ⟨k - ℓ, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩),
        by dsimp only; omega⟩
    · intro t ht
      simp only [Finset.mem_Ico] at ht
      have hsub : ((k - t : ℕ) : ℝ) = (k : ℝ) - (t : ℝ) := Nat.cast_sub (le_of_lt ht.2)
      rw [hsub]
      congr 1; ring
  rw [hreindex]
  have hsplit : ∑ ℓ ∈ Finset.Icc 1 (k - 1), (((k : ℝ) - (ℓ : ℝ)) / (ℓ : ℝ)) =
      (k : ℝ) * (∑ ℓ ∈ Finset.Icc 1 (k - 1), (ℓ : ℝ)⁻¹) - ((k - 1 : ℕ) : ℝ) := by
    have hterm : ∀ ℓ ∈ Finset.Icc 1 (k - 1),
        ((k : ℝ) - (ℓ : ℝ)) / (ℓ : ℝ) = (k : ℝ) * (ℓ : ℝ)⁻¹ - 1 := fun ℓ hℓ ↦ by
      have hℓ0 : (ℓ : ℝ) ≠ 0 := by
        simp only [Finset.mem_Icc] at hℓ
        exact_mod_cast (by omega : ℓ ≠ 0)
      field_simp [hℓ0]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Nat.card_Icc, nsmul_eq_mul, mul_one]
    congr 2
  rw [hsplit]
  have hharm : harmonicNum k = (∑ ℓ ∈ Finset.Icc 1 (k - 1), (ℓ : ℝ)⁻¹) + (k : ℝ)⁻¹ := by
    have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    conv_lhs => rw [hk_eq]
    rw [harmonicNum_succ, harmonicNum_eq_sum]
    simp [Nat.sub_add_cancel hk]
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hsub1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
  rw [hharm, hsub1]
  field_simp [hk0]
  ring

theorem sum_wasteRoundScale_eq_wasteScale {k m : ℕ} (hk : 1 ≤ k) (δ Δ : ℝ) :
    ∑ t ∈ Finset.Ico 1 k, wasteRoundScale k m δ Δ t = wasteScale k m δ Δ := by
  unfold wasteRoundScale wasteScale
  calc
    ∑ t ∈ Finset.Ico 1 k,
        (((m : ℝ) - 1) / (m : ℝ)) * ((t : ℝ) / ((k : ℝ) - (t : ℝ))) * (δ ^ 2 / Δ ^ 2)
        = (((m : ℝ) - 1) / (m : ℝ)) * (δ ^ 2 / Δ ^ 2) *
            ∑ t ∈ Finset.Ico 1 k, ((t : ℝ) / ((k : ℝ) - (t : ℝ))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ ↦ by ring
    _ = (((m : ℝ) - 1) / (m : ℝ)) * (δ ^ 2 / Δ ^ 2) * ((k : ℝ) * (harmonicNum k - 1)) := by
          rw [sum_t_div_k_sub_t hk]
    _ = (((m : ℝ) - 1) / (m : ℝ)) * ((k : ℝ) * δ ^ 2 / Δ ^ 2) * (harmonicNum k - 1) := by ring

private theorem one_add_sum_le_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    1 + ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 + f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hih := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    nlinarith

private theorem wasteRoundScale_nonneg {k m t : ℕ} {δ Δ : ℝ}
    (hm : 1 ≤ m) (htk : t < k) :
    0 ≤ wasteRoundScale k m δ Δ t := by
  unfold wasteRoundScale
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hkt : (0 : ℝ) < (k : ℝ) - (t : ℝ) := by
    have : (t : ℝ) < (k : ℝ) := by exact_mod_cast htk
    linarith
  have hm_sub : 0 ≤ (m : ℝ) - 1 := by linarith
  positivity

private theorem wasteProb_eq_zero_of_eq {k m h t : ℕ} {δ Δ : ℝ} (heq : t = m * h) :
    wasteProb k m δ Δ h t = 0 := by
  unfold wasteProb
  have hcast : (m * h : ℝ) - (t : ℝ) = 0 := by
    have : (t : ℝ) = (m * h : ℝ) := by exact_mod_cast heq
    linarith
  simp [hcast]

private theorem wasteProb_mem_Icc {k m h t : ℕ} {δ Δ : ℝ}
    (hm : 1 ≤ m) (hΔ : 0 < Δ)
    (hsep : 2 * (k : ℝ) * δ ^ 2 ≤ Δ ^ 2)
    (hht : h ≤ t) (ht_le : t ≤ m * h) (htk : t < k) :
    0 ≤ wasteProb k m δ Δ h t ∧ wasteProb k m δ Δ h t ≤ 1 / 2 := by
  unfold wasteProb
  have hnum_nn : 0 ≤ ((m * h : ℝ) - (t : ℝ)) * δ ^ 2 := by
    have htmh : (t : ℝ) ≤ (m * h : ℝ) := by exact_mod_cast ht_le
    nlinarith [sq_nonneg δ]
  have hkh : (1 : ℝ) ≤ (k : ℝ) - (h : ℝ) := by
    have : h + 1 ≤ k := lt_of_le_of_lt hht htk
    have : (h : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast this
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hden2_pos : 0 < (((k : ℝ) - (h : ℝ)) * (m : ℝ)) * Δ ^ 2 := by positivity
  have hden_pos : 0 < ((m * h : ℝ) - (t : ℝ)) * δ ^ 2 +
      (((k : ℝ) - (h : ℝ)) * (m : ℝ)) * Δ ^ 2 := by linarith
  constructor
  · exact div_nonneg hnum_nn (le_of_lt hden_pos)
  · rw [div_le_iff₀ hden_pos]
    have hhk : (h : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_of_lt (lt_of_le_of_lt hht htk)
    have hnum_le : ((m * h : ℝ) - (t : ℝ)) * δ ^ 2 ≤ (k : ℝ) * (m : ℝ) * δ ^ 2 := by
      have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg _
      have h1 : (m * h : ℝ) - (t : ℝ) ≤ (k : ℝ) * (m : ℝ) := by nlinarith
      exact mul_le_mul_of_nonneg_right h1 (sq_nonneg δ)
    have hden2_ge : 2 * (k : ℝ) * (m : ℝ) * δ ^ 2 ≤
        (((k : ℝ) - (h : ℝ)) * (m : ℝ)) * Δ ^ 2 := by
      have h1 : (m : ℝ) * Δ ^ 2 ≤ (((k : ℝ) - (h : ℝ)) * (m : ℝ)) * Δ ^ 2 := by
        nlinarith [sq_nonneg Δ]
      have h2 : 2 * (k : ℝ) * (m : ℝ) * δ ^ 2 ≤ (m : ℝ) * Δ ^ 2 := by nlinarith [hsep]
      linarith
    linarith

private theorem wasteProb_le_roundScale {k m h t : ℕ} {δ Δ : ℝ}
    (hm : 1 ≤ m) (hδ : 0 < δ) (hΔ : 0 < Δ)
    (hht : h ≤ t) (ht_le : t ≤ m * h) (htk : t < k) :
    wasteProb k m δ Δ h t ≤ wasteRoundScale k m δ Δ t := by
  by_cases heq : t = m * h
  · rw [wasteProb_eq_zero_of_eq heq]
    exact wasteRoundScale_nonneg hm htk
  · unfold wasteProb wasteRoundScale
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hkt_pos : (0 : ℝ) < (k : ℝ) - (t : ℝ) := by
      have : (t : ℝ) < (k : ℝ) := by exact_mod_cast htk
      linarith
    have hkh_ge : (k : ℝ) - (t : ℝ) ≤ (k : ℝ) - (h : ℝ) := by
      have : (h : ℝ) ≤ (t : ℝ) := by exact_mod_cast hht
      linarith
    have hkh_pos : (0 : ℝ) < (k : ℝ) - (h : ℝ) := lt_of_lt_of_le hkt_pos hkh_ge
    have hnum_pos : 0 < (((m * h : ℝ) - (t : ℝ)) * δ ^ 2) := by
      have hlt : t < m * h := lt_of_le_of_ne ht_le heq
      have hlt' : (t : ℝ) < (m * h : ℝ) := by exact_mod_cast hlt
      have : 0 < (m * h : ℝ) - (t : ℝ) := by linarith
      positivity
    have hnum_le : (m * h : ℝ) - (t : ℝ) ≤ ((m : ℝ) - 1) * (t : ℝ) := by
      have : (h : ℝ) ≤ (t : ℝ) := by exact_mod_cast hht
      nlinarith
    have hden2_pos : 0 < (((k : ℝ) - (h : ℝ)) * (m : ℝ)) * Δ ^ 2 := by positivity
    have hden3_pos : 0 < (((k : ℝ) - (t : ℝ)) * (m : ℝ)) * Δ ^ 2 := by positivity
    calc
      (((m * h : ℝ) - (t : ℝ)) * δ ^ 2) /
          ((((m * h : ℝ) - (t : ℝ)) * δ ^ 2) + (((k : ℝ) - (h : ℝ)) * (m : ℝ)) * Δ ^ 2)
          ≤ (((m * h : ℝ) - (t : ℝ)) * δ ^ 2) / ((((k : ℝ) - (h : ℝ)) * (m : ℝ)) * Δ ^ 2) :=
            div_le_div_of_nonneg_left (le_of_lt hnum_pos) hden2_pos (by linarith)
      _ ≤ (((m * h : ℝ) - (t : ℝ)) * δ ^ 2) / ((((k : ℝ) - (t : ℝ)) * (m : ℝ)) * Δ ^ 2) :=
            div_le_div_of_nonneg_left (le_of_lt hnum_pos) hden3_pos (by nlinarith [sq_nonneg Δ])
      _ ≤ ((((m : ℝ) - 1) * (t : ℝ)) * δ ^ 2) / ((((k : ℝ) - (t : ℝ)) * (m : ℝ)) * Δ ^ 2) :=
            div_le_div_of_nonneg_right (by nlinarith [sq_nonneg δ]) (le_of_lt hden3_pos)
      _ = (((m : ℝ) - 1) / (m : ℝ)) * ((t : ℝ) / ((k : ℝ) - (t : ℝ))) * (δ ^ 2 / Δ ^ 2) := by
            field_simp [ne_of_gt hm_pos, ne_of_gt hkt_pos, ne_of_gt hΔ]

private theorem wasteProb_diag_eq {k m s : ℕ} {δ Δ : ℝ}
    (hm : 1 ≤ m) (hΔ : 0 < Δ) (hsk : s < k) :
    wasteProb k m δ Δ s s =
      wasteRoundScale k m δ Δ s / (1 + wasteRoundScale k m δ Δ s) := by
  unfold wasteProb wasteRoundScale
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hks_pos : (0 : ℝ) < (k : ℝ) - (s : ℝ) := by
    have : (s : ℝ) < (k : ℝ) := by exact_mod_cast hsk
    linarith
  have hm_sub : 0 ≤ (m : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hb_nn : 0 ≤ (((m : ℝ) - 1) / (m : ℝ)) * ((s : ℝ) / ((k : ℝ) - (s : ℝ))) *
      (δ ^ 2 / Δ ^ 2) := by positivity
  have hden_pos : 0 < (((m * s : ℝ) - (s : ℝ)) * δ ^ 2) +
      (((k : ℝ) - (s : ℝ)) * (m : ℝ)) * Δ ^ 2 := by
    have h1 : 0 ≤ ((m * s : ℝ) - (s : ℝ)) * δ ^ 2 := by
      have : (m * s : ℝ) - (s : ℝ) = ((m : ℝ) - 1) * (s : ℝ) := by ring
      rw [this]; positivity
    have h2 : 0 < (((k : ℝ) - (s : ℝ)) * (m : ℝ)) * Δ ^ 2 := by positivity
    linarith
  have h1b_ne : 1 + (((m : ℝ) - 1) / (m : ℝ)) * ((s : ℝ) / ((k : ℝ) - (s : ℝ))) *
      (δ ^ 2 / Δ ^ 2) ≠ 0 := by linarith
  field_simp [ne_of_gt hm_pos, ne_of_gt hks_pos, ne_of_gt hΔ, ne_of_gt hden_pos, h1b_ne]
  ring

private theorem dpWaste_le_general {k m : ℕ} {δ Δ σ : ℝ}
    (hm : 1 ≤ m) (hδ : 0 < δ) (hΔ : 0 < Δ)
    (hsep : 2 * (k : ℝ) * δ ^ 2 ≤ Δ ^ 2) (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) :
    ∀ (rem : ℕ) (_hrem : rem ≤ k) (h : ℕ),
      1 ≤ h → h ≤ k - rem → k - rem ≤ m * h →
      dpWaste k m δ Δ σ h (k - rem) ≤
        (((k - rem) - h : ℕ) : ℝ) +
          (1 + σ) * ∑ s ∈ Finset.Ico (k - rem) k, wasteRoundScale k m δ Δ s := by
  intro rem
  induction rem with
  | zero =>
    intro _ h _ hhk _
    simp only [Nat.sub_zero] at hhk ⊢
    rw [dpWaste_terminal, Finset.Ico_self, Finset.sum_empty, mul_zero, add_zero, Nat.cast_sub hhk]
  | succ r ih =>
    intro hrem h hh1 hht ht_le
    let t := k - (r + 1)
    have htk : t < k := by omega
    have hkr : k - r = t + 1 := by omega
    have hr_le : r ≤ k := Nat.le_of_succ_le hrem
    have hIco : Finset.Ico t k = insert t (Finset.Ico (t + 1) k) := by
      ext s
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have ht_not : t ∉ Finset.Ico (t + 1) k := by simp
    rw [dpWaste_recurrence k m δ Δ σ htk]
    by_cases htmh : t = m * h
    · rw [wasteProb_eq_zero_of_eq htmh, mul_zero, zero_mul, sub_zero, zero_add, one_mul]
      have hih := ih hr_le (h + 1) (by omega) (by omega) (by nlinarith)
      rw [hkr] at hih
      have hsub_eq : t + 1 - (h + 1) = t - h := by omega
      rw [hsub_eq] at hih
      rw [hIco, Finset.sum_insert ht_not, mul_add]
      have hbt : 0 ≤ (1 + σ) * wasteRoundScale k m δ Δ t :=
        mul_nonneg (by linarith) (wasteRoundScale_nonneg hm htk)
      linarith
    · have ht_lt : t < m * h := lt_of_le_of_ne ht_le htmh
      have hw := wasteProb_mem_Icc hm hΔ hsep hht ht_le htk
      have hp0 : 0 ≤ (1 + σ) * wasteProb k m δ Δ h t := mul_nonneg (by linarith) hw.1
      have hp1 : (1 + σ) * wasteProb k m δ Δ h t ≤ 1 := by nlinarith
      have hih_h := ih hr_le h hh1 (by omega) (by omega)
      have hih_h1 := ih hr_le (h + 1) (by omega) (by omega) (by nlinarith)
      rw [hkr] at hih_h hih_h1
      have hsub1 : ((t + 1 - h : ℕ) : ℝ) = ((t - h : ℕ) : ℝ) + 1 := by
        have : t + 1 - h = (t - h) + 1 := by omega
        rw [this, Nat.cast_add, Nat.cast_one]
      have hsub2 : t + 1 - (h + 1) = t - h := by omega
      rw [hsub1] at hih_h
      rw [hsub2] at hih_h1
      have hcomb : (1 + σ) * wasteProb k m δ Δ h t * dpWaste k m δ Δ σ h (t + 1) +
          (1 - (1 + σ) * wasteProb k m δ Δ h t) * dpWaste k m δ Δ σ (h + 1) (t + 1) ≤
          ((t - h : ℕ) : ℝ) + (1 + σ) * wasteProb k m δ Δ h t +
            (1 + σ) * ∑ s ∈ Finset.Ico (t + 1) k, wasteRoundScale k m δ Δ s := by
        nlinarith
      have hprob_le : (1 + σ) * wasteProb k m δ Δ h t ≤
          (1 + σ) * wasteRoundScale k m δ Δ t :=
        mul_le_mul_of_nonneg_left (wasteProb_le_roundScale hm hδ hΔ hht ht_le htk) (by linarith)
      rw [hIco, Finset.sum_insert ht_not, mul_add]
      linarith

/-- **Lemma 5.5, upper bound (`lem:upper-lower-bound`, `main.tex:1170-1183`)**:
For any $0 \le \sigma < 1$, $\mathbf{E}_\sigma[I] \le (1 + \sigma) B$. -/
theorem dpWaste_le {k m : ℕ} {δ Δ σ : ℝ}
    (hk : 1 ≤ k) (hm : 1 ≤ m) (hδ : 0 < δ) (hΔ : 0 < Δ)
    (hsep : 2 * (k : ℝ) * δ ^ 2 ≤ Δ ^ 2) (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) :
    dpWaste k m δ Δ σ 1 1 ≤ (1 + σ) * wasteScale k m δ Δ := by
  have h := dpWaste_le_general hm hδ hΔ hsep hσ0 hσ1 (k - 1) (Nat.sub_le k 1) 1 le_rfl
    (by omega) (by omega)
  have h1 : k - (k - 1) = 1 := by omega
  rw [h1, Nat.sub_self, Nat.cast_zero, zero_add, sum_wasteRoundScale_eq_wasteScale hk] at h
  exact h

/-- **Lemma 5.5, part (1) (`lem:upper-lower-bound`, `main.tex:1173`)**:
$\mathbf{E}_0[I] \le B$. -/
theorem dpWaste_zero_le {k m : ℕ} {δ Δ : ℝ}
    (hk : 1 ≤ k) (hm : 1 ≤ m) (hδ : 0 < δ) (hΔ : 0 < Δ)
    (hsep : 2 * (k : ℝ) * δ ^ 2 ≤ Δ ^ 2) :
    dpWaste k m δ Δ 0 1 1 ≤ wasteScale k m δ Δ := by
  simpa using dpWaste_le hk hm hδ hΔ hsep le_rfl zero_lt_one

private theorem one_le_dpWaste_of_lt {k m : ℕ} {δ Δ σ : ℝ}
    (hm : 1 ≤ m) (hΔ : 0 < Δ)
    (hsep : 2 * (k : ℝ) * δ ^ 2 ≤ Δ ^ 2) (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) :
    ∀ (rem : ℕ) (_hrem : rem ≤ k) (h : ℕ),
      1 ≤ h → h < k - rem → k - rem ≤ m * h →
      1 ≤ dpWaste k m δ Δ σ h (k - rem) := by
  intro rem
  induction rem with
  | zero =>
    intro _ h _ hhk _
    rw [Nat.sub_zero, dpWaste_terminal]
    have : h + 1 ≤ k := hhk
    have : (h : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast this
    linarith
  | succ r ih =>
    intro hrem h hh1 hht ht_le
    let t := k - (r + 1)
    have htk : t < k := by omega
    have hkr : k - r = t + 1 := by omega
    have hr_le : r ≤ k := Nat.le_of_succ_le hrem
    rw [dpWaste_recurrence k m δ Δ σ htk]
    by_cases htmh : t = m * h
    · rw [wasteProb_eq_zero_of_eq htmh, mul_zero, zero_mul, sub_zero, zero_add, one_mul]
      have hih := ih hr_le (h + 1) (by omega) (by omega) (by nlinarith)
      rwa [hkr] at hih
    · have ht_lt : t < m * h := lt_of_le_of_ne ht_le htmh
      have hw := wasteProb_mem_Icc hm hΔ hsep (le_of_lt hht) ht_le htk
      have hp0 : 0 ≤ (1 + σ) * wasteProb k m δ Δ h t := mul_nonneg (by linarith) hw.1
      have hp1 : (1 + σ) * wasteProb k m δ Δ h t ≤ 1 := by nlinarith
      have hih1 := ih hr_le h hh1 (by omega) (by omega)
      have hih2 := ih hr_le (h + 1) (by omega) (by omega) (by nlinarith)
      rw [hkr] at hih1 hih2
      nlinarith

private theorem one_sub_prod_le_dpWaste_diag {k m : ℕ} {δ Δ σ : ℝ}
    (hm : 1 ≤ m) (hΔ : 0 < Δ)
    (hsep : 2 * (k : ℝ) * δ ^ 2 ≤ Δ ^ 2) (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) :
    ∀ (rem : ℕ) (_hrem : rem < k),
      1 - ∏ s ∈ Finset.Ico (k - rem) k, (1 - (1 + σ) * wasteProb k m δ Δ s s) ≤
        dpWaste k m δ Δ σ (k - rem) (k - rem) := by
  intro rem
  induction rem with
  | zero =>
    intro _
    rw [Nat.sub_zero, Finset.Ico_self, Finset.prod_empty, sub_self, dpWaste_terminal, sub_self]
  | succ r ih =>
    intro hrem
    let t := k - (r + 1)
    have ht1 : 1 ≤ t := by omega
    have htk : t < k := by omega
    have hkr : k - r = t + 1 := by omega
    have hIco : Finset.Ico t k = insert t (Finset.Ico (t + 1) k) := by
      ext s
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have ht_not : t ∉ Finset.Ico (t + 1) k := by simp
    have hih := ih (Nat.lt_of_succ_lt hrem)
    rw [hkr] at hih
    rw [dpWaste_recurrence k m δ Δ σ htk, hIco, Finset.prod_insert ht_not]
    have ht_le : t ≤ m * t := Nat.le_mul_of_pos_left t (by omega)
    by_cases htm : t = m * t
    · rw [wasteProb_eq_zero_of_eq htm]
      linarith
    · have ht_lt : t < m * t := lt_of_le_of_ne ht_le htm
      have hw := wasteProb_mem_Icc hm hΔ hsep le_rfl ht_le htk
      have hp0 : 0 ≤ (1 + σ) * wasteProb k m δ Δ t t := mul_nonneg (by linarith) hw.1
      have hp1 : (1 + σ) * wasteProb k m δ Δ t t ≤ 1 := by nlinarith
      have hge1 : 1 ≤ dpWaste k m δ Δ σ t (t + 1) := by
        have h' := one_le_dpWaste_of_lt hm hΔ hsep hσ0 hσ1 r (by omega) t ht1 (by omega)
          (by omega)
        rwa [hkr] at h'
      nlinarith

private theorem prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hih := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hih hfs (le_trans hfa hga)

/-- **Lemma 5.5, part (2) (`lem:upper-lower-bound`, `main.tex:1174, 1184-1193`)**:
For any $0 \le \sigma < 1$,
$$\mathbf{E}_\sigma[I] \ge 1 - \frac{e^{-\sigma B}}{1 + B}.$$ -/
theorem dpWaste_ge {k m : ℕ} {δ Δ σ : ℝ}
    (hk : 1 ≤ k) (hm : 1 ≤ m) (hΔ : 0 < Δ)
    (hsep : 2 * (k : ℝ) * δ ^ 2 ≤ Δ ^ 2) (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) :
    1 - Real.exp (-σ * wasteScale k m δ Δ) / (1 + wasteScale k m δ Δ) ≤
      dpWaste k m δ Δ σ 1 1 := by
  have hdiag := one_sub_prod_le_dpWaste_diag hm hΔ hsep hσ0 hσ1 (k - 1) (by omega)
  have hk1 : k - (k - 1) = 1 := by omega
  rw [hk1] at hdiag
  -- Rewrite each factor `1 - (1 + σ) * w[s, s] = (1 - σ * b[s]) / (1 + b[s])`.
  have hfac : ∀ s ∈ Finset.Ico 1 k,
      1 - (1 + σ) * wasteProb k m δ Δ s s =
        (1 - σ * wasteRoundScale k m δ Δ s) / (1 + wasteRoundScale k m δ Δ s) := fun s hs ↦ by
    have hsk : s < k := (Finset.mem_Ico.mp hs).2
    rw [wasteProb_diag_eq hm hΔ hsk]
    have hb_nn := wasteRoundScale_nonneg (δ := δ) (Δ := Δ) hm hsk
    have h1b : 1 + wasteRoundScale k m δ Δ s ≠ 0 := by linarith
    field_simp [h1b]
    ring
  have hprod_le :
      ∏ s ∈ Finset.Ico 1 k, (1 - (1 + σ) * wasteProb k m δ Δ s s) ≤
        Real.exp (-σ * wasteScale k m δ Δ) / (1 + wasteScale k m δ Δ) := by
    rw [Finset.prod_congr rfl hfac, Finset.prod_div_distrib]
    have hnum_le : ∏ s ∈ Finset.Ico 1 k, (1 - σ * wasteRoundScale k m δ Δ s) ≤
        Real.exp (-σ * wasteScale k m δ Δ) := by
      have hexp : Real.exp (-σ * wasteScale k m δ Δ) =
          ∏ s ∈ Finset.Ico 1 k, Real.exp (-σ * wasteRoundScale k m δ Δ s) := by
        rw [← Real.exp_sum, ← Finset.mul_sum, sum_wasteRoundScale_eq_wasteScale hk]
      rw [hexp]
      refine prod_le_prod_of_nonneg (Finset.Ico 1 k) _ _ (fun s hs ↦ ?_) (fun s _ ↦ ?_)
      · have hsk : s < k := (Finset.mem_Ico.mp hs).2
        have hb_nn := wasteRoundScale_nonneg (δ := δ) (Δ := Δ) hm hsk
        have hw := wasteProb_mem_Icc hm hΔ hsep (h := s) (t := s) le_rfl
          (Nat.le_mul_of_pos_left s (by omega)) hsk
        have hpos_frac : 0 ≤ 1 - (1 + σ) * wasteProb k m δ Δ s s := by nlinarith
        rw [hfac s hs] at hpos_frac
        exact (div_nonneg_iff.mp hpos_frac).resolve_right (fun h ↦ by linarith) |>.1
      · have := Real.add_one_le_exp (-σ * wasteRoundScale k m δ Δ s)
        linarith
    have hden_ge : 1 + wasteScale k m δ Δ ≤
        ∏ s ∈ Finset.Ico 1 k, (1 + wasteRoundScale k m δ Δ s) := by
      rw [← sum_wasteRoundScale_eq_wasteScale hk]
      exact one_add_sum_le_prod _ _ fun s hs ↦ wasteRoundScale_nonneg hm (Finset.mem_Ico.mp hs).2
    have hB_nn : 0 ≤ wasteScale k m δ Δ := by
      rw [← sum_wasteRoundScale_eq_wasteScale hk]
      exact Finset.sum_nonneg fun s hs ↦ wasteRoundScale_nonneg hm (Finset.mem_Ico.mp hs).2
    have hden_pos : 0 < 1 + wasteScale k m δ Δ := by linarith
    have hprod_pos : 0 < ∏ s ∈ Finset.Ico 1 k, (1 + wasteRoundScale k m δ Δ s) :=
      lt_of_lt_of_le hden_pos hden_ge
    calc
      (∏ s ∈ Finset.Ico 1 k, (1 - σ * wasteRoundScale k m δ Δ s)) /
          (∏ s ∈ Finset.Ico 1 k, (1 + wasteRoundScale k m δ Δ s))
          ≤ Real.exp (-σ * wasteScale k m δ Δ) /
              (∏ s ∈ Finset.Ico 1 k, (1 + wasteRoundScale k m δ Δ s)) :=
            div_le_div_of_nonneg_right hnum_le (le_of_lt hprod_pos)
      _ ≤ Real.exp (-σ * wasteScale k m δ Δ) / (1 + wasteScale k m δ Δ) :=
            div_le_div_of_nonneg_left (le_of_lt (Real.exp_pos _)) hden_pos hden_ge
  linarith

private theorem tendsto_dpWaste_div_wasteScale {k m : ℕ} {δ σ : ℝ}
    (hk : 2 ≤ k) (hm : 2 ≤ m) (hδ : 0 < δ) (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) :
    Tendsto (fun Δ : ℝ ↦ dpWaste k m δ Δ σ 1 1 / wasteScale k m δ Δ)
      atTop (𝓝 (1 + σ)) := by
  let B : ℝ → ℝ := fun Δ ↦ wasteScale k m δ Δ
  let c : ℝ := (((m : ℝ) - 1) / (m : ℝ)) * ((k : ℝ) * δ ^ 2) * (harmonicNum k - 1)
  have hc_pos : 0 < c := by
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hH : (3 : ℝ) / 2 ≤ harmonicNum k := harmonicNum_ge_three_halves hk
    have h1 : 0 < (m : ℝ) - 1 := by linarith
    have h2 : 0 < harmonicNum k - 1 := by linarith
    positivity
  have hB_eq : ∀ Δ : ℝ, B Δ = c * (Δ ^ 2)⁻¹ := fun Δ ↦ by
    unfold B wasteScale c
    ring
  have hinv_zero : Tendsto (fun Δ : ℝ ↦ (Δ ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  have hB_zero : Tendsto B atTop (𝓝 0) := by
    have h1 : Tendsto (fun Δ : ℝ ↦ c * (Δ ^ 2)⁻¹) atTop (𝓝 0) := by
      simpa using hinv_zero.const_mul c
    exact h1.congr fun Δ ↦ (hB_eq Δ).symm
  let R₀ : ℝ := max (2 * (k : ℝ) * δ + 1) 2
  have hR₀_props : ∀ Δ : ℝ, R₀ ≤ Δ →
      0 < Δ ∧ 2 * (k : ℝ) * δ ^ 2 ≤ Δ ^ 2 ∧ 0 < B Δ := fun Δ hΔ ↦ by
    have h1 : 2 * (k : ℝ) * δ + 1 ≤ Δ := le_trans (le_max_left _ _) hΔ
    have h2 : 2 ≤ Δ := le_trans (le_max_right _ _) hΔ
    have hΔ_pos : 0 < Δ := by linarith
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hsep : 2 * (k : ℝ) * δ ^ 2 ≤ Δ ^ 2 := by
      have hpos0 : 0 ≤ 2 * (k : ℝ) * δ := by positivity
      have hsq : (2 * (k : ℝ) * δ) ^ 2 ≤ Δ ^ 2 := by nlinarith
      have hfac : 2 * (k : ℝ) * δ ^ 2 ≤ (2 * (k : ℝ) * δ) ^ 2 := by nlinarith [sq_nonneg δ]
      linarith
    have hB_pos : 0 < B Δ := by rw [hB_eq]; positivity
    exact ⟨hΔ_pos, hsep, hB_pos⟩
  have hB_within : Tendsto B atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within B hB_zero ?_
    filter_upwards [eventually_ge_atTop R₀] with Δ hΔ
    exact ne_of_gt (hR₀_props Δ hΔ).2.2
  have hderiv : HasDerivAt (fun x : ℝ ↦ Real.exp (-σ * x)) (-σ) 0 := by
    have hlin : HasDerivAt (fun x : ℝ ↦ -σ * x) (-σ) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-σ)
    simpa using hlin.exp
  have hslope : Tendsto (fun Δ : ℝ ↦ (Real.exp (-σ * B Δ) - 1) / B Δ) atTop (𝓝 (-σ)) := by
    have h0 := hderiv.tendsto_slope_zero.comp hB_within
    refine h0.congr' ?_
    filter_upwards [eventually_ge_atTop R₀] with Δ hΔ
    simp only [Function.comp_apply, zero_add, mul_zero, Real.exp_zero, smul_eq_mul]
    ring
  have hlow_tendsto :
      Tendsto (fun Δ : ℝ ↦ (1 / (1 + B Δ)) * (1 - (Real.exp (-σ * B Δ) - 1) / B Δ))
        atTop (𝓝 (1 + σ)) := by
    have h1 : Tendsto (fun Δ : ℝ ↦ 1 / (1 + B Δ)) atTop (𝓝 (1 / (1 + 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add hB_zero) (by norm_num)
    have h2 : Tendsto (fun Δ : ℝ ↦ 1 - (Real.exp (-σ * B Δ) - 1) / B Δ) atTop (𝓝 (1 - -σ)) :=
      tendsto_const_nhds.sub hslope
    simpa using h1.mul h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tendsto tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop R₀] with Δ hΔ
    obtain ⟨hΔ_pos, hsep, hB_pos⟩ := hR₀_props Δ hΔ
    have hge := dpWaste_ge (k := k) (m := m) (by omega) (by omega) hΔ_pos hsep hσ0 hσ1
    have hdiv := div_le_div_of_nonneg_right hge (le_of_lt hB_pos)
    have halg : (1 - Real.exp (-σ * B Δ) / (1 + B Δ)) / B Δ =
        (1 / (1 + B Δ)) * (1 - (Real.exp (-σ * B Δ) - 1) / B Δ) := by
      have h1B : 1 + B Δ ≠ 0 := by linarith
      field_simp [ne_of_gt hB_pos, h1B]
      ring
    rwa [halg] at hdiv
  · filter_upwards [eventually_ge_atTop R₀] with Δ hΔ
    obtain ⟨hΔ_pos, hsep, hB_pos⟩ := hR₀_props Δ hΔ
    have hle := dpWaste_le (k := k) (m := m) (by omega) (by omega) hδ hΔ_pos hsep hσ0 hσ1
    exact (div_le_iff₀ hB_pos).mpr hle

/-- **Theorem 5.1, parametric simplex family (`thm:linear-noise-lower-bound`,
`main.tex:1067-1071, 1195-1203`)**:
For every $k \ge 2$, $m \ge 2$, $\delta > 0$, and $0 \le \varepsilon < 1$, the DP cost ratio
$F_\varepsilon[1, 1] / F_0[1, 1]$ on `simplexDataset k m δ Δ` converges to
$1 + \frac{\mathcal{H}_k - 1}{\mathcal{H}_k}\varepsilon \ge 1 + \frac{\varepsilon}{3}$
as $\Delta \to \infty$. -/
theorem tendsto_dpCost_ratio {k m : ℕ} {δ ε : ℝ}
    (hk : 2 ≤ k) (hm : 2 ≤ m) (hδ : 0 < δ) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    Tendsto (fun Δ : ℝ ↦ dpCost k m δ Δ ε 1 1 / dpCost k m δ Δ 0 1 1)
      atTop (𝓝 (1 + ((harmonicNum k - 1) / harmonicNum k) * ε)) := by
  let scale : ℝ := (k : ℝ) * ((m : ℝ) - 1) * δ ^ 2
  have hscale_pos : 0 < scale := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have : 0 < (m : ℝ) - 1 := by linarith
    positivity
  have hH_ge : (3 : ℝ) / 2 ≤ harmonicNum k := harmonicNum_ge_three_halves hk
  have hH_pos : 0 < harmonicNum k := by linarith
  have hH_sub_pos : 0 < harmonicNum k - 1 := by linarith
  have hσ_tendsto : ∀ σ : ℝ, 0 ≤ σ → σ < 1 →
      Tendsto (fun Δ : ℝ ↦ dpCost k m δ Δ σ 1 1 / scale)
        atTop (𝓝 (1 + (harmonicNum k - 1) * (1 + σ))) := fun σ hσ0 hσ1 ↦ by
    have hW := tendsto_dpWaste_div_wasteScale hk hm hδ hσ0 hσ1
    have hfac : Tendsto (fun Δ : ℝ ↦ 1 - δ ^ 2 / Δ ^ 2) atTop (𝓝 1) := by
      have h0 : Tendsto (fun Δ : ℝ ↦ δ ^ 2 * (Δ ^ 2)⁻¹) atTop (𝓝 (δ ^ 2 * 0)) :=
        (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))).const_mul (δ ^ 2)
      have h1 : Tendsto (fun Δ : ℝ ↦ 1 - δ ^ 2 * (Δ ^ 2)⁻¹) atTop (𝓝 (1 - δ ^ 2 * 0)) :=
        tendsto_const_nhds.sub h0
      simpa [div_eq_mul_inv] using h1
    have hprod : Tendsto
        (fun Δ : ℝ ↦ 1 + (1 - δ ^ 2 / Δ ^ 2) * (harmonicNum k - 1) *
          (dpWaste k m δ Δ σ 1 1 / wasteScale k m δ Δ))
        atTop (𝓝 (1 + 1 * (harmonicNum k - 1) * (1 + σ))) :=
      tendsto_const_nhds.add ((hfac.mul tendsto_const_nhds).mul hW)
    rw [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with Δ hΔ1
    have hΔ_pos : 0 < Δ := by linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hB_pos : 0 < wasteScale k m δ Δ := by
      unfold wasteScale
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have : 0 < (m : ℝ) - 1 := by linarith
      positivity
    rw [dpCost_eq_waste_relation]
    unfold scale wasteScale
    have hm1_ne : (m : ℝ) - 1 ≠ 0 := by
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    field_simp [ne_of_gt hΔ_pos, ne_of_gt hm_pos, hm1_ne, hk_ne, ne_of_gt hδ,
      ne_of_gt hH_sub_pos]
  have hnum := hσ_tendsto ε hε0 hε1
  have hden := hσ_tendsto 0 le_rfl zero_lt_one
  have hden_lim : 1 + (harmonicNum k - 1) * (1 + 0) = harmonicNum k := by ring
  rw [hden_lim] at hden
  have hquot := hnum.div hden (ne_of_gt hH_pos)
  have hlim_eq : (1 + (harmonicNum k - 1) * (1 + ε)) / harmonicNum k =
      1 + ((harmonicNum k - 1) / harmonicNum k) * ε := by
    field_simp [ne_of_gt hH_pos]
    ring
  rw [hlim_eq] at hquot
  refine hquot.congr' ?_
  filter_upwards with Δ
  exact div_div_div_cancel_right₀ (ne_of_gt hscale_pos) _ _

/-- **Theorem 5.1 (`thm:linear-noise-lower-bound`, `main.tex:1067-1071, 1195-1203`)**:
For every $k \ge 2$ and $0 \le \varepsilon < 1$, there exists a family of well-separated Euclidean
$k$-means instances $X(R)$ (`simplexDataset k 2 1 R`, with $\Delta / \delta = R$) whose optimal
clusters are the $k$ simplices for all $R \ge R_0$, together with a valid $\varepsilon$-noisy
`AdaptiveAdversary` on $X(R)$ for each $R \ge R_0$, such that as $R = \Delta / \delta \to \infty$
the ratio of noisy to exact $k$-means++ expected cost converges to
$$1 + \frac{\mathcal{H}_k - 1}{\mathcal{H}_k}\varepsilon \ge 1 + \frac{\varepsilon}{3}.$$ -/
theorem linear_noise_lower_bound {k : ℕ} {ε : ℝ} (hk : 2 ≤ k) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    ∃ (d : ℕ) (R₀ : ℝ) (X : ℝ → Finset (EuclideanSpace ℝ (Fin d)))
      (hX : ∀ R ≥ R₀, (X R).Nonempty)
      (hkk : ∀ R ≥ R₀, k ≤ (X R).card)
      (adv : ∀ R ≥ R₀, AdaptiveAdversary (X R) k ε),
      (∀ R ≥ R₀, ∃ P : Fin k → Finset (EuclideanSpace ℝ (Fin d)), IsOptimalPartition (X R) k P) ∧
      Tendsto (fun R : ℝ ↦
        if hR : R ≥ R₀ then
          (adv R hR).expectedCost /
            (exactD2Adversary (X R) k ε (hX R hR) (by omega) (hkk R hR) hε0 hε1).expectedCost
        else 0)
        atTop (𝓝 (1 + ((harmonicNum k - 1) / harmonicNum k) * ε)) ∧
      1 + ε / 3 ≤ 1 + ((harmonicNum k - 1) / harmonicNum k) * ε := by
  let R₀ : ℝ := 2 * (k : ℝ) + 2
  have hR_props : ∀ R : ℝ, R ≥ R₀ →
      0 < R ∧ (1 : ℝ) < R ∧ 2 * (k : ℝ) * (1 : ℝ) ^ 2 ≤ R ^ 2 ∧
      (k : ℝ) * ((2 - 1 : ℕ) : ℝ) * (1 : ℝ) ^ 2 < R ^ 2 := fun R hR ↦ by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hR2 : 2 * (k : ℝ) + 2 ≤ R := hR
    refine ⟨by linarith, by linarith, ?_, ?_⟩
    · nlinarith
    · simp only [Nat.reduceSub, Nat.cast_one, mul_one, one_pow]
      nlinarith
  have hX : ∀ R ≥ R₀, (simplexDataset k 2 1 R).Nonempty := fun R hR ↦ by
    have hΔ := (hR_props R hR).2.1
    exact Finset.card_pos.mp (by rw [simplexDataset_card zero_lt_one hΔ]; omega)
  have hkk : ∀ R ≥ R₀, k ≤ (simplexDataset k 2 1 R).card := fun R hR ↦ by
    have hΔ := (hR_props R hR).2.1
    rw [simplexDataset_card zero_lt_one hΔ]
    omega
  refine ⟨k * 2 + k, R₀, fun R ↦ simplexDataset k 2 1 R, hX, hkk,
    fun R hR ↦ linearLowerAdversary hk (le_refl 2) zero_lt_one (hR_props R hR).1
      (hR_props R hR).2.2.1 hε0 le_rfl hε1, ?_, ?_, ?_⟩
  · intro R hR
    exact ⟨simplexCluster k 2 1 R,
      simplexPartition_isOptimal (by omega) (by omega) zero_lt_one (hR_props R hR).2.1
        (hR_props R hR).2.2.2⟩
  · refine (tendsto_dpCost_ratio hk (le_refl 2) zero_lt_one hε0 hε1).congr' ?_
    filter_upwards [eventually_ge_atTop R₀] with R hR
    simp only [hR, ↓reduceDIte]
    have hnum := linearLowerAdversary_expectedCost_eq_dpCost hk (le_refl 2) zero_lt_one
      (hR_props R hR).1 (hR_props R hR).2.2.1 hε0 le_rfl hε1
    have hden := linearLowerAdversary_zero_expectedCost_eq_exact hk (le_refl 2) zero_lt_one
      (hR_props R hR).1 (hR_props R hR).2.2.1 hε0 hε1
    dsimp only at hden
    rw [hnum, hden]
  · have hthird := harmonic_ratio_ge_third hk
    nlinarith

end WasteBoundsAndLimit

end Papers.arxiv_2608_02318

end
