module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi-Yu Lin, "A Sklar-Type Decomposition for
   Positive Binary Distributions and a Gibbs Interpretation", arXiv:2610.12805 (v1),
   https://arxiv.org/abs/2610.12805. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_12805.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Bipartite $2 \times 2$ Binary Tables, Odds Ratio, and Bipartite Sklar Decomposition

This module formalizes the bipartite ($N = 2$) warmup and bipartite Sklar decomposition of
Sections 2.3 and 4.1 of `arXiv:2610.12805v1`.

## Main declarations

* `Papers.«arxiv-2610.12805».oddsRatio`: the cross-product odds ratio
  $\omega(p) = \frac{p_{++} p_{--}}{p_{+-} p_{-+}}$ of a $2 \times 2$ binary table.
* `Papers.«arxiv-2610.12805».localReweightRel_iff_oddsRatio_eq`: completeness of the odds ratio
  as an invariant of bipartite local positive reweighting ($p \sim q \iff \omega(p) = \omega(q)$).
* `Papers.«arxiv-2610.12805».exampleTable2x2` and `Papers.«arxiv-2610.12805».exampleUniformRep2x2`:
  the explicit $2 \times 2$ numerical example with $\omega = 4$ and its uniform-margin
  representative.
* `Papers.«arxiv-2610.12805».bipartiteUniformRep`: the general uniform-margin representative
  $\gamma_p$ in terms of $\sqrt{\omega}$.
* `Papers.«arxiv-2610.12805».bipartiteParamTable`,
  `Papers.«arxiv-2610.12805».strictMonoOn_bipartiteOddsParam`, and
  `Papers.«arxiv-2610.12805».existsUnique_bipartite_of_marginals_oddsRatio`: strict monotonicity
  and boundary limits of $\omega(z)$ on $(\max(0, u+v-1), \min(u, v))$, yielding the bipartite
  Sklar bijection $(u, v, \omega) \leftrightarrow p$.

## Source correspondence

* Section 2.3 (`subsec:warmup`, `eq:odds-ratio`, `eq:2x2-reweighting`,
  `eq:2x2-complete-invariant`, `eq:2x2-canonical-representative`): bipartite odds ratio,
  reweighting equivalence, numerical example, and canonical uniform-margin table.
* Section 4.1 (`subsec:sklar-bipartite`, `eq:two-body-fixed-marginals`, `eq:omega-z`,
  `eq:omega-monotone`, `eq:bipartite-sklar`): bipartite Sklar-type bijection.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_12805

open scoped BigOperators Topology

/-- Construct a bipartite binary configuration $(s, t) \in \{-1, +1\}^2$. -/
def config2 (s t : ℤˣ) : BinaryConfig 2 := fun i => if i = 0 then s else t

@[simp]
theorem config2_zero (s t : ℤˣ) : config2 s t 0 = s := rfl

@[simp]
theorem config2_one (s t : ℤˣ) : config2 s t 1 = t := rfl

theorem config2_eq_iff (s₁ t₁ s₂ t₂ : ℤˣ) :
    config2 s₁ t₁ = config2 s₂ t₂ ↔ s₁ = s₂ ∧ t₁ = t₂ := by
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem config2_eta (x : BinaryConfig 2) : config2 (x 0) (x 1) = x := by
  ext i
  fin_cases i <;> rfl

/-- Sum over `BinaryConfig 2` expands into the four cells $(+,+), (+,-), (-,+), (-,-)$. -/
theorem sum_binaryConfig2 (f : BinaryConfig 2 → ℝ) :
    ∑ x : BinaryConfig 2, f x =
      f (config2 1 1) + f (config2 1 (-1)) + f (config2 (-1) 1) + f (config2 (-1) (-1)) := by
  have huniv : (Finset.univ : Finset (BinaryConfig 2)) =
      {config2 1 1, config2 1 (-1), config2 (-1) 1, config2 (-1) (-1)} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rw [← config2_eta x]
    rcases Int.units_eq_one_or (x 0) with h0 | h0 <;>
      rcases Int.units_eq_one_or (x 1) with h1 | h1 <;>
      simp [h0, h1]
  rw [huniv]
  rw [Finset.sum_insert (by simp [config2_eq_iff])]
  rw [Finset.sum_insert (by simp [config2_eq_iff])]
  rw [Finset.sum_insert (by simp [config2_eq_iff])]
  rw [Finset.sum_singleton]
  ring

/-- Cell probability $p_{++} = p(+1, +1)$ of a $2 \times 2$ binary distribution. -/
noncomputable def pPP (p : PMF (BinaryConfig 2)) : ℝ := prob p (config2 1 1)

theorem pPP_def (p : PMF (BinaryConfig 2)) : pPP p = prob p (config2 1 1) := rfl

/-- Cell probability $p_{+-} = p(+1, -1)$ of a $2 \times 2$ binary distribution. -/
noncomputable def pPM (p : PMF (BinaryConfig 2)) : ℝ := prob p (config2 1 (-1))

theorem pPM_def (p : PMF (BinaryConfig 2)) : pPM p = prob p (config2 1 (-1)) := rfl

/-- Cell probability $p_{-+} = p(-1, +1)$ of a $2 \times 2$ binary distribution. -/
noncomputable def pMP (p : PMF (BinaryConfig 2)) : ℝ := prob p (config2 (-1) 1)

theorem pMP_def (p : PMF (BinaryConfig 2)) : pMP p = prob p (config2 (-1) 1) := rfl

/-- Cell probability $p_{--} = p(-1, -1)$ of a $2 \times 2$ binary distribution. -/
noncomputable def pMM (p : PMF (BinaryConfig 2)) : ℝ := prob p (config2 (-1) (-1))

theorem pMM_def (p : PMF (BinaryConfig 2)) : pMM p = prob p (config2 (-1) (-1)) := rfl

theorem sum_four_cells (p : PMF (BinaryConfig 2)) :
    pPP p + pPM p + pMP p + pMM p = 1 := by
  have h := sum_prob p
  rw [sum_binaryConfig2] at h
  exact h

theorem marginalPlus_zero_eq (p : PMF (BinaryConfig 2)) :
    marginalPlus p 0 = pPP p + pPM p := by
  classical
  rw [marginalPlus_eq_sum]
  have hfilt : (Finset.univ.filter fun x : BinaryConfig 2 => x 0 = 1) =
      {config2 1 1, config2 1 (-1)} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    rw [← config2_eta x]
    rcases Int.units_eq_one_or (x 0) with h0 | h0 <;>
      rcases Int.units_eq_one_or (x 1) with h1 | h1 <;>
      simp [h0, h1, config2_eq_iff]
  rw [hfilt, Finset.sum_pair (by simp [config2_eq_iff])]
  rfl

theorem marginalPlus_one_eq (p : PMF (BinaryConfig 2)) :
    marginalPlus p 1 = pPP p + pMP p := by
  classical
  rw [marginalPlus_eq_sum]
  have hfilt : (Finset.univ.filter fun x : BinaryConfig 2 => x 1 = 1) =
      {config2 1 1, config2 (-1) 1} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    rw [← config2_eta x]
    rcases Int.units_eq_one_or (x 0) with h0 | h0 <;>
      rcases Int.units_eq_one_or (x 1) with h1 | h1 <;>
      simp [h0, h1, config2_eq_iff]
  rw [hfilt, Finset.sum_pair (by simp [config2_eq_iff])]
  rfl

/-- Construct a $2 \times 2$ binary probability table from four positive entries summing to $1$. -/
noncomputable def mkTable2x2 (aPP aPM aMP aMM : ℝ)
    (hPP : 0 < aPP) (hPM : 0 < aPM) (hMP : 0 < aMP) (hMM : 0 < aMM)
    (hsum : aPP + aPM + aMP + aMM = 1) : PMF (BinaryConfig 2) :=
  mkPositiveTable
    (fun x => if x 0 = 1 then (if x 1 = 1 then aPP else aPM) else (if x 1 = 1 then aMP else aMM))
    (fun x => by
      rcases Int.units_eq_one_or (x 0) with h0 | h0 <;>
        rcases Int.units_eq_one_or (x 1) with h1 | h1 <;>
        simp [h0, h1, hPP, hPM, hMP, hMM])
    (by
      rw [sum_binaryConfig2]
      simpa [config2] using hsum)

@[simp]
theorem pPP_mkTable2x2 {aPP aPM aMP aMM : ℝ}
    (hPP : 0 < aPP) (hPM : 0 < aPM) (hMP : 0 < aMP) (hMM : 0 < aMM)
    (hsum : aPP + aPM + aMP + aMM = 1) :
    pPP (mkTable2x2 aPP aPM aMP aMM hPP hPM hMP hMM hsum) = aPP := by
  simp [pPP, mkTable2x2]

@[simp]
theorem pPM_mkTable2x2 {aPP aPM aMP aMM : ℝ}
    (hPP : 0 < aPP) (hPM : 0 < aPM) (hMP : 0 < aMP) (hMM : 0 < aMM)
    (hsum : aPP + aPM + aMP + aMM = 1) :
    pPM (mkTable2x2 aPP aPM aMP aMM hPP hPM hMP hMM hsum) = aPM := by
  simp [pPM, mkTable2x2]

@[simp]
theorem pMP_mkTable2x2 {aPP aPM aMP aMM : ℝ}
    (hPP : 0 < aPP) (hPM : 0 < aPM) (hMP : 0 < aMP) (hMM : 0 < aMM)
    (hsum : aPP + aPM + aMP + aMM = 1) :
    pMP (mkTable2x2 aPP aPM aMP aMM hPP hPM hMP hMM hsum) = aMP := by
  simp [pMP, mkTable2x2]

@[simp]
theorem pMM_mkTable2x2 {aPP aPM aMP aMM : ℝ}
    (hPP : 0 < aPP) (hPM : 0 < aPM) (hMP : 0 < aMP) (hMM : 0 < aMM)
    (hsum : aPP + aPM + aMP + aMM = 1) :
    pMM (mkTable2x2 aPP aPM aMP aMM hPP hPM hMP hMM hsum) = aMM := by
  simp [pMM, mkTable2x2]

theorem isPositiveTable_mkTable2x2 (aPP aPM aMP aMM : ℝ)
    (hPP : 0 < aPP) (hPM : 0 < aPM) (hMP : 0 < aMP) (hMM : 0 < aMM)
    (hsum : aPP + aPM + aMP + aMM = 1) :
    IsPositiveTable (mkTable2x2 aPP aPM aMP aMM hPP hPM hMP hMM hsum) := by
  rw [isPositiveTable_iff_prob_pos]
  intro x
  dsimp [mkTable2x2]
  rw [prob_mkPositiveTable]
  rcases Int.units_eq_one_or (x 0) with h0 | h0 <;>
    rcases Int.units_eq_one_or (x 1) with h1 | h1 <;>
    simp [h0, h1, hPP, hPM, hMP, hMM]

/-- Cross-product odds ratio $\omega(p) = \frac{p_{++} p_{--}}{p_{+-} p_{-+}}$ of a $2 \times 2$
probability table. -/
noncomputable def oddsRatio (p : PMF (BinaryConfig 2)) : ℝ :=
  (pPP p * pMM p) / (pPM p * pMP p)

theorem oddsRatio_def (p : PMF (BinaryConfig 2)) :
    oddsRatio p = (pPP p * pMM p) / (pPM p * pMP p) := rfl

theorem oddsRatio_pos {p : PMF (BinaryConfig 2)} (hp : IsPositiveTable p) :
    0 < oddsRatio p :=
  div_pos (mul_pos (hp.prob_pos _) (hp.prob_pos _)) (mul_pos (hp.prob_pos _) (hp.prob_pos _))

/-- Invariance of the odds ratio under bipartite local positive reweighting. -/
theorem oddsRatio_reweightTable (p : PMF (BinaryConfig 2)) (hp : IsPositiveTable p)
    (f : Fin 2 → ℤˣ → ℝ) (hf : ∀ i s, 0 < f i s) :
    oddsRatio (reweightTable p hp f hf) = oddsRatio p := by
  have hZ : (reweightPartition p f) ≠ 0 := (reweightPartition_pos hp hf).ne'
  have ha1 : f 0 1 ≠ 0 := (hf 0 1).ne'
  have ha2 : f 0 (-1) ≠ 0 := (hf 0 (-1)).ne'
  have hb1 : f 1 1 ≠ 0 := (hf 1 1).ne'
  have hb2 : f 1 (-1) ≠ 0 := (hf 1 (-1)).ne'
  have hPM : pPM p ≠ 0 := (hp.prob_pos _).ne'
  have hMP : pMP p ≠ 0 := (hp.prob_pos _).ne'
  simp only [oddsRatio, pPP, pPM, pMP, pMM, prob_reweightTable, Fin.prod_univ_two, config2_zero,
    config2_one]
  field_simp [hZ, ha1, ha2, hb1, hb2, hPM, hMP]

/-- Completeness of the odds ratio: two strictly positive $2 \times 2$ tables belong to the same
local-reweighting equivalence class if and only if they have the same odds ratio. -/
theorem localReweightRel_iff_oddsRatio_eq {p q : PMF (BinaryConfig 2)}
    (hp : IsPositiveTable p) (hq : IsPositiveTable q) :
    LocalReweightRel p q ↔ oddsRatio p = oddsRatio q := by
  constructor
  · rintro ⟨_, _, f, hf, rfl⟩
    exact (oddsRatio_reweightTable p hp f hf).symm
  · intro hω
    let f : Fin 2 → ℤˣ → ℝ := fun i s =>
      if i = 0 then
        (if s = 1 then pPP q / pPP p else pMP q / pMP p)
      else
        (if s = 1 then 1 else (pPM q * pPP p) / (pPP q * pPM p))
    have hf : ∀ i s, 0 < f i s := by
      intro i s
      fin_cases i <;> rcases Int.units_eq_one_or s with rfl | rfl <;>
        simp [f, pPP, pPM, pMP, hp.prob_pos, hq.prob_pos]
    have hPP_ne : pPP p ≠ 0 := (hp.prob_pos _).ne'
    have hPM_ne : pPM p ≠ 0 := (hp.prob_pos _).ne'
    have hMP_ne : pMP p ≠ 0 := (hp.prob_pos _).ne'
    have hqPP_ne : pPP q ≠ 0 := (hq.prob_pos _).ne'
    have hqPM_ne : pPM q ≠ 0 := (hq.prob_pos _).ne'
    have hqMP_ne : pMP q ≠ 0 := (hq.prob_pos _).ne'
    have hcross : pPP p * pMM p * (pPM q * pMP q) = pPP q * pMM q * (pPM p * pMP p) := by
      have := hω
      simp only [oddsRatio] at this
      field_simp [hPM_ne, hMP_ne, hqPM_ne, hqMP_ne] at this
      linarith
    have hZ : reweightPartition p f = 1 := by
      rw [reweightPartition_def, sum_binaryConfig2]
      have hMM_term : prob p (config2 (-1) (-1)) * (∏ i : Fin 2, f i (config2 (-1) (-1) i)) =
          pMM q := by
        simp only [Fin.prod_univ_two, config2_zero, config2_one, f]
        change pMM p * ((pMP q / pMP p) * ((pPM q * pPP p) / (pPP q * pPM p))) = pMM q
        field_simp [hMP_ne, hqPP_ne, hPM_ne]
        linear_combination hcross
      have h1 : prob p (config2 1 1) * (∏ i : Fin 2, f i (config2 1 1 i)) = pPP q := by
        simp only [Fin.prod_univ_two, config2_zero, config2_one, f]
        change pPP p * ((pPP q / pPP p) * 1) = pPP q
        field_simp [hPP_ne]
      have h2 : prob p (config2 1 (-1)) * (∏ i : Fin 2, f i (config2 1 (-1) i)) = pPM q := by
        simp only [Fin.prod_univ_two, config2_zero, config2_one, f]
        change pPM p * ((pPP q / pPP p) * ((pPM q * pPP p) / (pPP q * pPM p))) = pPM q
        field_simp [hPP_ne, hqPP_ne, hPM_ne]
      have h3 : prob p (config2 (-1) 1) * (∏ i : Fin 2, f i (config2 (-1) 1 i)) = pMP q := by
        simp only [Fin.prod_univ_two, config2_zero, config2_one, f]
        change pMP p * ((pMP q / pMP p) * 1) = pMP q
        field_simp [hMP_ne]
      calc
        _ = pPP q + pPM q + pMP q + pMM q := by linarith [h1, h2, h3, hMM_term]
        _ = 1 := sum_four_cells q
    refine ⟨hp, hq, f, hf, ?_⟩
    apply pmf_ext_prob
    intro x
    rw [prob_reweightTable, hZ, div_one, ← config2_eta x]
    rcases Int.units_eq_one_or (x 0) with h0 | h0 <;>
      rcases Int.units_eq_one_or (x 1) with h1 | h1 <;>
      rw [h0, h1]
    · have hf0 : f 0 1 = pPP q / pPP p := by simp [f]
      have hf1 : f 1 1 = 1 := by simp [f]
      simp only [Fin.prod_univ_two, config2_zero, config2_one, hf0, hf1]
      change pPP q = pPP p * ((pPP q / pPP p) * 1)
      field_simp [hPP_ne]
    · have hf0 : f 0 1 = pPP q / pPP p := by simp [f]
      have hf1 : f 1 (-1) = (pPM q * pPP p) / (pPP q * pPM p) := by simp [f]
      simp only [Fin.prod_univ_two, config2_zero, config2_one, hf0, hf1]
      change pPM q = pPM p * ((pPP q / pPP p) * ((pPM q * pPP p) / (pPP q * pPM p)))
      field_simp [hPP_ne, hqPP_ne, hPM_ne]
    · have hf0 : f 0 (-1) = pMP q / pMP p := by simp [f]
      have hf1 : f 1 1 = 1 := by simp [f]
      simp only [Fin.prod_univ_two, config2_zero, config2_one, hf0, hf1]
      change pMP q = pMP p * ((pMP q / pMP p) * 1)
      field_simp [hMP_ne]
    · have hf0 : f 0 (-1) = pMP q / pMP p := by simp [f]
      have hf1 : f 1 (-1) = (pPM q * pPP p) / (pPP q * pPM p) := by simp [f]
      simp only [Fin.prod_univ_two, config2_zero, config2_one, hf0, hf1]
      change pMM q = pMM p * ((pMP q / pMP p) * ((pPM q * pPP p) / (pPP q * pPM p)))
      field_simp [hMP_ne, hqPP_ne, hPM_ne]
      linear_combination -hcross

/-- Concrete $2 \times 2$ probability table $p$ with entries $(4/9, 2/9; 1/9, 2/9)$. -/
noncomputable def exampleTable2x2 : PMF (BinaryConfig 2) :=
  mkTable2x2 (4 / 9) (2 / 9) (1 / 9) (2 / 9) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- Uniform-margin representative $\gamma_p$ with entries $(1/3, 1/6; 1/6, 1/3)$ in the same
equivalence class as `exampleTable2x2`. -/
noncomputable def exampleUniformRep2x2 : PMF (BinaryConfig 2) :=
  mkTable2x2 (1 / 3) (1 / 6) (1 / 6) (1 / 3) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem exampleTable2x2_properties :
    IsPositiveTable exampleTable2x2 ∧
      marginalPlus exampleTable2x2 0 = 2 / 3 ∧
      marginalPlus exampleTable2x2 1 = 5 / 9 ∧
      oddsRatio exampleTable2x2 = 4 ∧
      IsPositiveTable exampleUniformRep2x2 ∧
      marginalPlus exampleUniformRep2x2 0 = 1 / 2 ∧
      marginalPlus exampleUniformRep2x2 1 = 1 / 2 ∧
      oddsRatio exampleUniformRep2x2 = 4 ∧
      LocalReweightRel exampleTable2x2 exampleUniformRep2x2 := by
  have hp : IsPositiveTable exampleTable2x2 := isPositiveTable_mkTable2x2 _ _ _ _ _ _ _ _ _
  have hγ : IsPositiveTable exampleUniformRep2x2 := isPositiveTable_mkTable2x2 _ _ _ _ _ _ _ _ _
  have hm0 : marginalPlus exampleTable2x2 0 = 2 / 3 := by
    rw [marginalPlus_zero_eq]; dsimp [exampleTable2x2]; simp; norm_num
  have hm1 : marginalPlus exampleTable2x2 1 = 5 / 9 := by
    rw [marginalPlus_one_eq]; dsimp [exampleTable2x2]; simp; norm_num
  have hωp : oddsRatio exampleTable2x2 = 4 := by
    dsimp [oddsRatio, exampleTable2x2]; simp; norm_num
  have hγm0 : marginalPlus exampleUniformRep2x2 0 = 1 / 2 := by
    rw [marginalPlus_zero_eq]; dsimp [exampleUniformRep2x2]; simp; norm_num
  have hγm1 : marginalPlus exampleUniformRep2x2 1 = 1 / 2 := by
    rw [marginalPlus_one_eq]; dsimp [exampleUniformRep2x2]; simp; norm_num
  have hωγ : oddsRatio exampleUniformRep2x2 = 4 := by
    dsimp [oddsRatio, exampleUniformRep2x2]; simp; norm_num
  refine ⟨hp, hm0, hm1, hωp, hγ, hγm0, hγm1, hωγ, ?_⟩
  rw [localReweightRel_iff_oddsRatio_eq hp hγ, hωp, hωγ]

/-- Explicit row reweighting $a_+ = 3/4, a_- = 3/2, b_+ = b_- = 1$ mapping
`exampleTable2x2` to `exampleUniformRep2x2`. -/
theorem reweightTable_exampleTable2x2_eq :
    let hp := exampleTable2x2_properties.1
    let f : Fin 2 → ℤˣ → ℝ := fun i s =>
      if i = 0 then (if s = 1 then 3 / 4 else 3 / 2) else 1
    have hf : ∀ i s, 0 < f i s := fun i s => by
      dsimp [f]
      fin_cases i <;> rcases Int.units_eq_one_or s with rfl | rfl <;> norm_num
    reweightTable exampleTable2x2 hp f hf = exampleUniformRep2x2 := by
  intro hp f hf
  have hpart : reweightPartition exampleTable2x2 f = 1 := by
    rw [reweightPartition_def, sum_binaryConfig2]
    simp only [f, Fin.prod_univ_two, config2_zero, config2_one]
    change pPP exampleTable2x2 * ((3 / 4) * 1) + pPM exampleTable2x2 * ((3 / 4) * 1) +
      pMP exampleTable2x2 * ((3 / 2) * 1) + pMM exampleTable2x2 * ((3 / 2) * 1) = 1
    dsimp [exampleTable2x2]
    simp
    norm_num
  apply pmf_ext_prob
  intro x
  rw [prob_reweightTable, hpart, div_one, ← config2_eta x]
  rcases Int.units_eq_one_or (x 0) with h0 | h0 <;>
    rcases Int.units_eq_one_or (x 1) with h1 | h1 <;>
    rw [h0, h1]
  · change pPP exampleTable2x2 * (∏ i : Fin 2, f i (config2 1 1 i)) = pPP exampleUniformRep2x2
    dsimp [exampleTable2x2, exampleUniformRep2x2, f]
    simp [config2_zero]
    norm_num
  · change pPM exampleTable2x2 * (∏ i : Fin 2, f i (config2 1 (-1) i)) =
      pPM exampleUniformRep2x2
    dsimp [exampleTable2x2, exampleUniformRep2x2, f]
    simp [config2_zero]
    norm_num
  · change pMP exampleTable2x2 * (∏ i : Fin 2, f i (config2 (-1) 1 i)) =
      pMP exampleUniformRep2x2
    dsimp [exampleTable2x2, exampleUniformRep2x2, f]
    simp [config2_zero]
    norm_num
  · change pMM exampleTable2x2 * (∏ i : Fin 2, f i (config2 (-1) (-1) i)) =
      pMM exampleUniformRep2x2
    dsimp [exampleTable2x2, exampleUniformRep2x2, f]
    simp [config2_zero]
    norm_num

/-- The canonical uniform-margin $2 \times 2$ probability table
$\gamma_\omega = \frac{1}{2(1 + \sqrt{\omega})} \begin{pmatrix} \sqrt{\omega} & 1 \\
1 & \sqrt{\omega} \end{pmatrix}$ for $\omega > 0$. -/
noncomputable def bipartiteUniformRep (ω : ℝ) (hω : 0 < ω) : PMF (BinaryConfig 2) :=
  let s := Real.sqrt ω
  let d := 2 * (1 + s)
  have hs : 0 < s := Real.sqrt_pos.2 hω
  have hd : 0 < d := by positivity
  mkTable2x2 (s / d) (1 / d) (1 / d) (s / d)
    (div_pos hs hd) (div_pos zero_lt_one hd) (div_pos zero_lt_one hd) (div_pos hs hd)
    (by
      dsimp [d]
      field_simp [hd.ne']
      ring)

theorem isPositiveTable_bipartiteUniformRep (ω : ℝ) (hω : 0 < ω) :
    IsPositiveTable (bipartiteUniformRep ω hω) := by
  dsimp [bipartiteUniformRep]
  apply isPositiveTable_mkTable2x2

theorem marginalPlus_bipartiteUniformRep_zero (ω : ℝ) (hω : 0 < ω) :
    marginalPlus (bipartiteUniformRep ω hω) 0 = 1 / 2 := by
  rw [marginalPlus_zero_eq]
  dsimp [bipartiteUniformRep]
  simp only [pPP_mkTable2x2, pPM_mkTable2x2]
  have hd : 1 + Real.sqrt ω ≠ 0 := by positivity
  field_simp [hd]
  ring

theorem marginalPlus_bipartiteUniformRep_one (ω : ℝ) (hω : 0 < ω) :
    marginalPlus (bipartiteUniformRep ω hω) 1 = 1 / 2 := by
  rw [marginalPlus_one_eq]
  dsimp [bipartiteUniformRep]
  simp only [pPP_mkTable2x2, pMP_mkTable2x2]
  have hd : 1 + Real.sqrt ω ≠ 0 := by positivity
  field_simp [hd]
  ring

theorem oddsRatio_bipartiteUniformRep (ω : ℝ) (hω : 0 < ω) :
    oddsRatio (bipartiteUniformRep ω hω) = ω := by
  dsimp [oddsRatio, bipartiteUniformRep]
  simp only [pPP_mkTable2x2, pPM_mkTable2x2, pMP_mkTable2x2, pMM_mkTable2x2]
  have hd : 2 * (1 + Real.sqrt ω) ≠ 0 := by positivity
  field_simp [hd]
  exact Real.sq_sqrt hω.le

theorem localReweightRel_bipartiteUniformRep {p : PMF (BinaryConfig 2)}
    (hp : IsPositiveTable p) :
    LocalReweightRel p (bipartiteUniformRep (oddsRatio p) (oddsRatio_pos hp)) := by
  rw [localReweightRel_iff_oddsRatio_eq hp
    (isPositiveTable_bipartiteUniformRep (oddsRatio p) (oddsRatio_pos hp)),
    oddsRatio_bipartiteUniformRep]

/-- Uniqueness of the uniform-margin $2 \times 2$ representative $\gamma_p$: any strictly positive
table in $[p]$ with uniform marginals $(1/2, 1/2)$ equals `bipartiteUniformRep (oddsRatio p)`. -/
theorem bipartiteUniformRep_eq_of_uniform_margin {p q : PMF (BinaryConfig 2)}
    (hp : IsPositiveTable p) (hq : IsPositiveTable q) (hrel : LocalReweightRel p q)
    (hq0 : marginalPlus q 0 = 1 / 2) (hq1 : marginalPlus q 1 = 1 / 2) :
    q = bipartiteUniformRep (oddsRatio p) (oddsRatio_pos hp) := by
  have hω : oddsRatio q = oddsRatio p :=
    ((localReweightRel_iff_oddsRatio_eq hp hq).1 hrel).symm
  have hqPP : pPP q = Real.sqrt (oddsRatio p) / (2 * (1 + Real.sqrt (oddsRatio p))) := by
    have h0 : pPP q + pPM q = 1 / 2 := by rw [← marginalPlus_zero_eq, hq0]
    have h1 : pPP q + pMP q = 1 / 2 := by rw [← marginalPlus_one_eq, hq1]
    have hsum := sum_four_cells q
    have hPM : pPM q = 1 / 2 - pPP q := by linarith
    have hMP : pMP q = 1 / 2 - pPP q := by linarith
    have hMM : pMM q = pPP q := by linarith
    have hPP_pos : 0 < pPP q := hq.prob_pos _
    have hPM_pos : 0 < pPM q := hq.prob_pos _
    have hsq : (pPP q / pPM q) ^ 2 = oddsRatio p := by
      rw [← hω, oddsRatio_def, hMM, hMP, hPM]
      field_simp [hPM_pos.ne']
    have hrat : pPP q / pPM q = Real.sqrt (oddsRatio p) := by
      rw [← hsq, Real.sqrt_sq (div_pos hPP_pos hPM_pos).le]
    have hmul : pPP q = Real.sqrt (oddsRatio p) * (1 / 2 - pPP q) := by
      rw [← hPM, ← hrat, div_mul_cancel₀ _ hPM_pos.ne']
    have hlin : (1 + Real.sqrt (oddsRatio p)) * pPP q = Real.sqrt (oddsRatio p) / 2 := by
      linarith
    have hd : 1 + Real.sqrt (oddsRatio p) ≠ 0 := by positivity
    field_simp [hd]
    linarith
  apply pmf_ext_prob
  intro x
  rw [← config2_eta x]
  have h0 : pPP q + pPM q = 1 / 2 := by rw [← marginalPlus_zero_eq, hq0]
  have h1 : pPP q + pMP q = 1 / 2 := by rw [← marginalPlus_one_eq, hq1]
  have hsum := sum_four_cells q
  have hγ0 : pPP (bipartiteUniformRep (oddsRatio p) (oddsRatio_pos hp)) +
      pPM (bipartiteUniformRep (oddsRatio p) (oddsRatio_pos hp)) = 1 / 2 := by
    rw [← marginalPlus_zero_eq, marginalPlus_bipartiteUniformRep_zero]
  have hγ1 : pPP (bipartiteUniformRep (oddsRatio p) (oddsRatio_pos hp)) +
      pMP (bipartiteUniformRep (oddsRatio p) (oddsRatio_pos hp)) = 1 / 2 := by
    rw [← marginalPlus_one_eq, marginalPlus_bipartiteUniformRep_one]
  have hγsum := sum_four_cells (bipartiteUniformRep (oddsRatio p) (oddsRatio_pos hp))
  have hγPP : pPP (bipartiteUniformRep (oddsRatio p) (oddsRatio_pos hp)) =
      Real.sqrt (oddsRatio p) / (2 * (1 + Real.sqrt (oddsRatio p))) := by
    dsimp [bipartiteUniformRep]; simp
  rcases Int.units_eq_one_or (x 0) with hx0 | hx0 <;>
    rcases Int.units_eq_one_or (x 1) with hx1 | hx1 <;>
    rw [hx0, hx1]
  · change pPP q = pPP (bipartiteUniformRep (oddsRatio p) (oddsRatio_pos hp)); linarith
  · change pPM q = pPM (bipartiteUniformRep (oddsRatio p) (oddsRatio_pos hp)); linarith
  · change pMP q = pMP (bipartiteUniformRep (oddsRatio p) (oddsRatio_pos hp)); linarith
  · change pMM q = pMM (bipartiteUniformRep (oddsRatio p) (oddsRatio_pos hp)); linarith

/-- Lower Fréchet–Hoeffding bound $\max(0, u + v - 1)$ for $p_{++}$ given marginals $(u, v)$. -/
def zLow (u v : ℝ) : ℝ := max 0 (u + v - 1)

/-- Upper Fréchet–Hoeffding bound $\min(u, v)$ for $p_{++}$ given marginals $(u, v)$. -/
def zHigh (u v : ℝ) : ℝ := min u v

theorem zLow_lt_zHigh {u v : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    zLow u v < zHigh u v :=
  lt_min (max_lt hu.1 (by linarith [hv.2])) (max_lt hv.1 (by linarith [hu.2]))

/-- Bipartite probability table $p(z)$ with fixed one-body marginals $u, v \in (0, 1)$ and
$p_{++} = z \in (\max(0, u+v-1), \min(u, v))$. -/
noncomputable def bipartiteParamTable (u v z : ℝ) (hz : z ∈ Set.Ioo (zLow u v) (zHigh u v)) :
    PMF (BinaryConfig 2) :=
  have hz0 : 0 < z := lt_of_le_of_lt (le_max_left _ _) hz.1
  have hz1 : 0 < 1 - u - v + z := by
    have := lt_of_le_of_lt (le_max_right 0 (u + v - 1)) hz.1
    linarith
  have hzu : 0 < u - z := sub_pos.2 (lt_of_lt_of_le hz.2 (min_le_left _ _))
  have hzv : 0 < v - z := sub_pos.2 (lt_of_lt_of_le hz.2 (min_le_right _ _))
  mkTable2x2 z (u - z) (v - z) (1 - u - v + z) hz0 hzu hzv hz1 (by ring)

theorem isPositiveTable_bipartiteParamTable (u v z : ℝ)
    (hz : z ∈ Set.Ioo (zLow u v) (zHigh u v)) :
    IsPositiveTable (bipartiteParamTable u v z hz) := by
  dsimp [bipartiteParamTable]
  apply isPositiveTable_mkTable2x2

theorem marginalPlus_bipartiteParamTable_zero (u v z : ℝ)
    (hz : z ∈ Set.Ioo (zLow u v) (zHigh u v)) :
    marginalPlus (bipartiteParamTable u v z hz) 0 = u := by
  rw [marginalPlus_zero_eq]
  dsimp [bipartiteParamTable]
  simp only [pPP_mkTable2x2, pPM_mkTable2x2]
  ring

theorem marginalPlus_bipartiteParamTable_one (u v z : ℝ)
    (hz : z ∈ Set.Ioo (zLow u v) (zHigh u v)) :
    marginalPlus (bipartiteParamTable u v z hz) 1 = v := by
  rw [marginalPlus_one_eq]
  dsimp [bipartiteParamTable]
  simp only [pPP_mkTable2x2, pMP_mkTable2x2]
  ring

/-- Odds ratio function $\omega(z) = \frac{z(1 - u - v + z)}{(u - z)(v - z)}$ for fixed
marginals $(u, v)$. -/
noncomputable def bipartiteOddsParam (u v z : ℝ) : ℝ :=
  (z * (1 - u - v + z)) / ((u - z) * (v - z))

theorem oddsRatio_bipartiteParamTable (u v z : ℝ) (hz : z ∈ Set.Ioo (zLow u v) (zHigh u v)) :
    oddsRatio (bipartiteParamTable u v z hz) = bipartiteOddsParam u v z := by
  dsimp [oddsRatio, bipartiteParamTable, bipartiteOddsParam]
  simp only [pPP_mkTable2x2, pPM_mkTable2x2, pMP_mkTable2x2, pMM_mkTable2x2]

theorem bipartiteOddsParam_pos {u v z : ℝ} (hz : z ∈ Set.Ioo (zLow u v) (zHigh u v)) :
    0 < bipartiteOddsParam u v z := by
  rw [← oddsRatio_bipartiteParamTable u v z hz]
  exact oddsRatio_pos (isPositiveTable_bipartiteParamTable u v z hz)

/-- Derivative of $\log \omega(z)$ on $(\max(0, u+v-1), \min(u, v))$:
$\frac{d}{dz}\log\omega(z) = \frac{1}{z} + \frac{1}{u - z} + \frac{1}{v - z} +
\frac{1}{1 - u - v + z} > 0$. -/
theorem hasDerivAt_log_bipartiteOddsParam {u v z : ℝ}
    (hz : z ∈ Set.Ioo (zLow u v) (zHigh u v)) :
    HasDerivAt (fun t => Real.log (bipartiteOddsParam u v t))
      (1 / z + 1 / (u - z) + 1 / (v - z) + 1 / (1 - u - v + z)) z := by
  have hz0 : 0 < z := lt_of_le_of_lt (le_max_left _ _) hz.1
  have hz1 : 0 < 1 - u - v + z := by
    have := lt_of_le_of_lt (le_max_right 0 (u + v - 1)) hz.1
    linarith
  have hzu : 0 < u - z := sub_pos.2 (lt_of_lt_of_le hz.2 (min_le_left _ _))
  have hzv : 0 < v - z := sub_pos.2 (lt_of_lt_of_le hz.2 (min_le_right _ _))
  have heq : ∀ᶠ t in 𝓝 z, Real.log (bipartiteOddsParam u v t) =
      Real.log t + Real.log (1 - u - v + t) - Real.log (u - t) - Real.log (v - t) := by
    have hopen : IsOpen (Set.Ioo (zLow u v) (zHigh u v)) := isOpen_Ioo
    filter_upwards [hopen.mem_nhds hz] with t ht
    have ht0 : 0 < t := lt_of_le_of_lt (le_max_left _ _) ht.1
    have ht1 : 0 < 1 - u - v + t := by
      have := lt_of_le_of_lt (le_max_right 0 (u + v - 1)) ht.1
      linarith
    have htu : 0 < u - t := sub_pos.2 (lt_of_lt_of_le ht.2 (min_le_left _ _))
    have htv : 0 < v - t := sub_pos.2 (lt_of_lt_of_le ht.2 (min_le_right _ _))
    dsimp [bipartiteOddsParam]
    rw [Real.log_div (mul_pos ht0 ht1).ne' (mul_pos htu htv).ne',
      Real.log_mul ht0.ne' ht1.ne', Real.log_mul htu.ne' htv.ne']
    ring
  have hd1 : HasDerivAt (fun t : ℝ => Real.log t) (1 / z) z := by
    simpa [one_div] using Real.hasDerivAt_log hz0.ne'
  have hd2 : HasDerivAt (fun t : ℝ => Real.log (1 - u - v + t)) (1 / (1 - u - v + z)) z := by
    have hinner : HasDerivAt (fun t : ℝ => 1 - u - v + t) 1 z := by
      simpa using (hasDerivAt_id z).const_add (1 - u - v)
    simpa [one_div] using hinner.log hz1.ne'
  have hd3 : HasDerivAt (fun t : ℝ => Real.log (u - t)) (-(1 / (u - z))) z := by
    have hinner : HasDerivAt (fun t : ℝ => u - t) (-1) z := by
      simpa using (hasDerivAt_id z).const_sub u
    simpa [one_div, neg_div] using hinner.log hzu.ne'
  have hd4 : HasDerivAt (fun t : ℝ => Real.log (v - t)) (-(1 / (v - z))) z := by
    have hinner : HasDerivAt (fun t : ℝ => v - t) (-1) z := by
      simpa using (hasDerivAt_id z).const_sub v
    simpa [one_div, neg_div] using hinner.log hzv.ne'
  have hsum : HasDerivAt
      (fun t => Real.log t + Real.log (1 - u - v + t) - Real.log (u - t) - Real.log (v - t))
      (1 / z + 1 / (u - z) + 1 / (v - z) + 1 / (1 - u - v + z)) z := by
    convert ((hd1.add hd2).sub hd3).sub hd4 using 1
    ring
  exact hsum.congr_of_eventuallyEq heq

/-- Strict monotonicity of $\omega(z)$ on $(\max(0, u+v-1), \min(u, v))$. -/
theorem strictMonoOn_bipartiteOddsParam (u v : ℝ) :
    StrictMonoOn (bipartiteOddsParam u v) (Set.Ioo (zLow u v) (zHigh u v)) := by
  have hlog_mono : StrictMonoOn (fun z => Real.log (bipartiteOddsParam u v z))
      (Set.Ioo (zLow u v) (zHigh u v)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) ?_ ?_
    · intro z hz
      exact (hasDerivAt_log_bipartiteOddsParam hz).continuousAt.continuousWithinAt
    · rw [interior_Ioo]
      intro z hz
      rw [(hasDerivAt_log_bipartiteOddsParam hz).deriv]
      have hz0 : 0 < z := lt_of_le_of_lt (le_max_left _ _) hz.1
      have hz1 : 0 < 1 - u - v + z := by
        have := lt_of_le_of_lt (le_max_right 0 (u + v - 1)) hz.1
        linarith
      have hzu : 0 < u - z := sub_pos.2 (lt_of_lt_of_le hz.2 (min_le_left _ _))
      have hzv : 0 < v - z := sub_pos.2 (lt_of_lt_of_le hz.2 (min_le_right _ _))
      positivity
  intro z₁ hz₁ z₂ hz₂ hlt
  have h1 := hlog_mono hz₁ hz₂ hlt
  rwa [Real.log_lt_log_iff (bipartiteOddsParam_pos hz₁) (bipartiteOddsParam_pos hz₂)] at h1

theorem continuousOn_bipartiteOddsParam {u v : ℝ} :
    ContinuousOn (bipartiteOddsParam u v) (Set.Ioo (zLow u v) (zHigh u v)) := by
  intro z hz
  have hzu : 0 < u - z := sub_pos.2 (lt_of_lt_of_le hz.2 (min_le_left _ _))
  have hzv : 0 < v - z := sub_pos.2 (lt_of_lt_of_le hz.2 (min_le_right _ _))
  unfold bipartiteOddsParam
  fun_prop (disch := positivity)

/-- Boundary limit $\omega(z) \to 0$ as $z \to \max(0, u+v-1)^+$. -/
theorem tendsto_bipartiteOddsParam_nhdsGT_zLow {u v : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    Filter.Tendsto (bipartiteOddsParam u v) (𝓝[>] zLow u v) (𝓝 0) := by
  have hlt : zLow u v < zHigh u v := zLow_lt_zHigh hu hv
  have hden_pos : 0 < (u - zLow u v) * (v - zLow u v) := by
    have h1 : 0 < u - zLow u v := sub_pos.2 (lt_of_lt_of_le hlt (min_le_left _ _))
    have h2 : 0 < v - zLow u v := sub_pos.2 (lt_of_lt_of_le hlt (min_le_right _ _))
    exact mul_pos h1 h2
  have hnum_zero : zLow u v * (1 - u - v + zLow u v) = 0 := by
    dsimp [zLow]
    rcases le_total 0 (u + v - 1) with h | h
    · rw [max_eq_right h]; ring
    · rw [max_eq_left h]; ring
  have hcont : ContinuousAt (bipartiteOddsParam u v) (zLow u v) := by
    unfold bipartiteOddsParam
    fun_prop (disch := exact hden_pos.ne')
  have heval : bipartiteOddsParam u v (zLow u v) = 0 := by
    dsimp [bipartiteOddsParam]
    rw [hnum_zero, zero_div]
  rw [← heval]
  exact hcont.continuousWithinAt

/-- Boundary limit $\omega(z) \to +\infty$ as $z \to \min(u, v)^-$. -/
theorem tendsto_bipartiteOddsParam_nhdsLT_zHigh {u v : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    Filter.Tendsto (bipartiteOddsParam u v) (𝓝[<] zHigh u v) Filter.atTop := by
  have hlt : zLow u v < zHigh u v := zLow_lt_zHigh hu hv
  have hnum_pos : 0 < zHigh u v * (1 - u - v + zHigh u v) := by
    have h1 : 0 < zHigh u v := lt_of_le_of_lt (le_max_left _ _) hlt
    have h2 : 0 < 1 - u - v + zHigh u v := by
      have := lt_of_le_of_lt (le_max_right 0 (u + v - 1)) hlt
      linarith
    exact mul_pos h1 h2
  have hnum_tend : Filter.Tendsto (fun z => z * (1 - u - v + z))
      (𝓝[<] zHigh u v) (𝓝 (zHigh u v * (1 - u - v + zHigh u v))) := by
    exact ((continuous_id.mul (continuous_const.add continuous_id)).continuousAt
      ).continuousWithinAt
  have hden_zero : (u - zHigh u v) * (v - zHigh u v) = 0 := by
    dsimp [zHigh]
    rcases le_total u v with h | h
    · rw [min_eq_left h]; ring
    · rw [min_eq_right h]; ring
  have hden_tend : Filter.Tendsto (fun z => (u - z) * (v - z))
      (𝓝[<] zHigh u v) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · rw [← hden_zero]
      exact (((continuous_const.sub continuous_id).mul
        (continuous_const.sub continuous_id)).continuousAt).continuousWithinAt
    · filter_upwards [self_mem_nhdsWithin] with z hz
      change z < zHigh u v at hz
      have hzu : 0 < u - z := sub_pos.2 (lt_of_lt_of_le hz (min_le_left _ _))
      have hzv : 0 < v - z := sub_pos.2 (lt_of_lt_of_le hz (min_le_right _ _))
      exact mul_pos hzu hzv
  exact hnum_tend.pos_mul_atTop hnum_pos (Filter.Tendsto.inv_tendsto_nhdsGT_zero hden_tend)

/-- Bipartite Sklar bijection: given arbitrary one-body marginals $u, v \in (0, 1)$ and an
arbitrary odds ratio $\omega > 0$, there exists a unique strictly positive $2 \times 2$ probability
table $p$ having marginals $(u, v)$ and odds ratio $\omega$. -/
theorem existsUnique_bipartite_of_marginals_oddsRatio {u v ω : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioo (0 : ℝ) 1) (hω : 0 < ω) :
    ∃! p : PMF (BinaryConfig 2),
      IsPositiveTable p ∧ marginalPlus p 0 = u ∧ marginalPlus p 1 = v ∧ oddsRatio p = ω := by
  have hlt : zLow u v < zHigh u v := zLow_lt_zHigh hu hv
  have hnear_low : ∃ z₁ ∈ Set.Ioo (zLow u v) (zHigh u v), bipartiteOddsParam u v z₁ < ω := by
    have hev1 : ∀ᶠ z in 𝓝[>] zLow u v, bipartiteOddsParam u v z < ω :=
      (tendsto_bipartiteOddsParam_nhdsGT_zLow hu hv).eventually (gt_mem_nhds hω)
    have hev2 : ∀ᶠ z in 𝓝[>] zLow u v, z < zHigh u v :=
      nhdsWithin_le_nhds (eventually_lt_nhds hlt)
    obtain ⟨z₁, hz1_ω, hz1_hi, hz1_lo⟩ := (hev1.and (hev2.and self_mem_nhdsWithin)).exists
    exact ⟨z₁, ⟨hz1_lo, hz1_hi⟩, hz1_ω⟩
  have hnear_high : ∃ z₂ ∈ Set.Ioo (zLow u v) (zHigh u v), ω < bipartiteOddsParam u v z₂ := by
    have hev1 : ∀ᶠ z in 𝓝[<] zHigh u v, ω < bipartiteOddsParam u v z :=
      (tendsto_bipartiteOddsParam_nhdsLT_zHigh hu hv).eventually (Filter.eventually_gt_atTop ω)
    have hev2 : ∀ᶠ z in 𝓝[<] zHigh u v, zLow u v < z :=
      nhdsWithin_le_nhds (eventually_gt_nhds hlt)
    obtain ⟨z₂, hz2_ω, hz2_lo, hz2_hi⟩ := (hev1.and (hev2.and self_mem_nhdsWithin)).exists
    exact ⟨z₂, ⟨hz2_lo, hz2_hi⟩, hz2_ω⟩
  obtain ⟨z₁, hz₁, hω₁⟩ := hnear_low
  obtain ⟨z₂, hz₂, hω₂⟩ := hnear_high
  have hz₁₂ : z₁ ≤ z₂ := by
    by_contra hnot
    push Not at hnot
    have := strictMonoOn_bipartiteOddsParam u v hz₂ hz₁ hnot
    linarith
  have hIcc : Set.Icc z₁ z₂ ⊆ Set.Ioo (zLow u v) (zHigh u v) :=
    fun z hz => ⟨lt_of_lt_of_le hz₁.1 hz.1, lt_of_le_of_lt hz.2 hz₂.2⟩
  have hmem_ivt : ω ∈ Set.Icc (bipartiteOddsParam u v z₁) (bipartiteOddsParam u v z₂) :=
    ⟨hω₁.le, hω₂.le⟩
  obtain ⟨z, hz_icc, hz_eq⟩ :=
    intermediate_value_Icc hz₁₂ (continuousOn_bipartiteOddsParam.mono hIcc) hmem_ivt
  have hz : z ∈ Set.Ioo (zLow u v) (zHigh u v) := hIcc hz_icc
  refine ⟨bipartiteParamTable u v z hz,
    ⟨isPositiveTable_bipartiteParamTable u v z hz,
      marginalPlus_bipartiteParamTable_zero u v z hz,
      marginalPlus_bipartiteParamTable_one u v z hz,
      by rw [oddsRatio_bipartiteParamTable, hz_eq]⟩, ?_⟩
  rintro q ⟨hq_pos, hq0, hq1, hqω⟩
  have hzq : pPP q ∈ Set.Ioo (zLow u v) (zHigh u v) := by
    have hPP : 0 < pPP q := hq_pos.prob_pos _
    have hPM : 0 < pPM q := hq_pos.prob_pos _
    have hMP : 0 < pMP q := hq_pos.prob_pos _
    have hMM : 0 < pMM q := hq_pos.prob_pos _
    have hm0 : pPP q + pPM q = u := by rw [← marginalPlus_zero_eq, hq0]
    have hm1 : pPP q + pMP q = v := by rw [← marginalPlus_one_eq, hq1]
    have hsum := sum_four_cells q
    dsimp [zLow, zHigh]
    exact ⟨max_lt hPP (by linarith), lt_min (by linarith) (by linarith)⟩
  have hq_eq_param : q = bipartiteParamTable u v (pPP q) hzq := by
    have hm0 : pPP q + pPM q = u := by rw [← marginalPlus_zero_eq, hq0]
    have hm1 : pPP q + pMP q = v := by rw [← marginalPlus_one_eq, hq1]
    have hsum := sum_four_cells q
    apply pmf_ext_prob
    intro x
    rw [← config2_eta x]
    rcases Int.units_eq_one_or (x 0) with h0 | h0 <;>
      rcases Int.units_eq_one_or (x 1) with h1 | h1 <;>
      rw [h0, h1]
    · change pPP q = prob (bipartiteParamTable u v (pPP q) hzq) (config2 1 1)
      dsimp [bipartiteParamTable]; rw [← pPP]; simp
    · change pPM q = prob (bipartiteParamTable u v (pPP q) hzq) (config2 1 (-1))
      dsimp [bipartiteParamTable]; rw [← pPM]; simp; linarith
    · change pMP q = prob (bipartiteParamTable u v (pPP q) hzq) (config2 (-1) 1)
      dsimp [bipartiteParamTable]; rw [← pMP]; simp; linarith
    · change pMM q = prob (bipartiteParamTable u v (pPP q) hzq) (config2 (-1) (-1))
      dsimp [bipartiteParamTable]; rw [← pMM]; simp; linarith
  have hω_eq : bipartiteOddsParam u v (pPP q) = bipartiteOddsParam u v z := by
    rw [← oddsRatio_bipartiteParamTable u v (pPP q) hzq, ← hq_eq_param, hqω, hz_eq]
  have hpPP_eq : pPP q = z :=
    (strictMonoOn_bipartiteOddsParam u v).injOn hzq hz hω_eq
  subst hpPP_eq
  exact hq_eq_param

end Papers.arxiv_2610_12805
