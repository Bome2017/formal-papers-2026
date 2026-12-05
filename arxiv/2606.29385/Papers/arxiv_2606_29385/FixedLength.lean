module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zoltán Lóránt Nagy, Balázs Patkós,
   "Chain Covers in the Boolean Lattice", arXiv:2606.29385, https://arxiv.org/abs/2606.29385.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.LovaszStein
public import Papers.arxiv_2606_29385.Defs
public import Papers.arxiv_2606_29385.LayeredBound
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2: Fixed Chain Length Upper Bounds

This module formalizes Section 2 (`\label{sec:fixed}`, `chain_covers.tex:158-170, 234-467`) of
Nagy and Patkós, *"Chain Covers in the Boolean Lattice"* (`arXiv:2606.29385`):

1. **Section 2.1 — Lovász–Stein fractional cover rounding (`Theorem 2.1`)**:
   - `lovasz_stein_fractional_cover`, `lovasz_stein_fractional_cover_of_inter_le`, and
     `lovasz_stein_fractional_cover_log`.
2. **Section 2.2 — Gap types, dense types, entropy identity, and `Lemma 2.2`**:
   - `gapTypeCount` ($T_{\mathbf{a}}$), `gapRatio` ($\rho(\mathbf{a})$),
     `denseGapTypesWithThreshold`, `denseGapTypeCount` ($D_{n,r}(A)$), `IsDenseGapVector`,
     `IsSparseGapVector`, `denseGapTypes`, `sparseGapTypes`.
   - `shannonEntropy`, `klDivergenceUniform`, and `log_sub_shannonEntropy_eq_klDivergenceUniform`
     ($\log(r + 1) - H(\mathbf{p}) = D(\mathbf{p} \| \mathbf{u})$).
   - `card_denseGapTypes_le` and `card_denseGapTypes_isBigO`
     ($|\text{dense types}| = O_r((n \log n)^{r/2})$).
3. **Section 2.3 — The uniform fractional cover (`chain_covers.tex:348-384`)**:
   - `permTraceSet`, `maximalChainFamily`, `permTraceFamily`, `uniformCoverWeight`,
     `fractionalCoverWeight_uniformCoverWeight`, `sum_uniformCoverWeight_covering_eq_gapRatio`,
     and `isFractionalSetCoverOn_strictChains_uniformCoverWeight`.
4. **Sections 2.4 & 2.5 — Variable-$r$ dense–sparse bound, uniform rounding, and `Theorem 1.4`**:
   - `chainCoverNumber_le_harmonic_dense_add_sparse`,
     `chainCoverNumber_le_layeredMax_mul_harmonic_choose`,
     `chainCoverNumber_le_layeredMax_mul_one_add_log_choose`,
     `chainCoverNumber_le_layeredMax_mul_one_add_mul_log`,
     `chainCoverNumber_fixed_length_upper_bound`, and
     `eventually_chainCoverNumber_le_fixed_length`.
5. **Section 2.6 — Small values table**:
   - General balanced multinomial formula `layeredMax_eq_balanced` and exact values of $M(n, 2)$
     for $1 \le n \le 9$ and $M(6, 3) = 180$.
-/

public section

open Finset Filter
open scoped BigOperators Topology

namespace Papers.arxiv_2606_29385

/-! ### 2.1 Lovász–Stein fractional cover rounding (Theorem 2.1) -/

/-- **Theorem 2.1 (Lovász–Stein)** (`\label{thm:LS}`, `chain_covers.tex:242-255`):
If `(𝒮, w)` is a fractional set cover of a finite universe `𝒰` with total weight
`τ* = fractionalCoverWeight 𝒮 w` and every `S ∈ 𝒮` has size at most `q`, then `𝒰` admits an
integral subcover `𝒞 ⊆ 𝒮` of size at most `H_q · τ*`. -/
theorem lovasz_stein_fractional_cover {α : Type*} [DecidableEq α]
    {𝒰 : Finset α} {𝒮 : Finset (Finset α)} {w : Finset α → ℝ} {q : ℕ}
    (hw : IsFractionalSetCoverOn 𝒰 𝒮 w) (hq : ∀ S ∈ 𝒮, #S ≤ q) :
    ∃ 𝒞 ⊆ 𝒮, IsSetCoverOn 𝒰 𝒞 ∧
      (#𝒞 : ℝ) ≤ (harmonic q : ℝ) * fractionalCoverWeight 𝒮 w :=
  Finset.exists_setCover_card_le_harmonic_mul hw hq

/-- Intersection-size form of **Theorem 2.1 (Lovász–Stein)**:
if every `S ∈ 𝒮` intersects `𝒰` in at most `q` elements, then `𝒰` admits an integral subcover
`𝒞 ⊆ 𝒮` of size at most `H_q · τ*`. -/
theorem lovasz_stein_fractional_cover_of_inter_le {α : Type*} [DecidableEq α]
    {𝒰 : Finset α} {𝒮 : Finset (Finset α)} {w : Finset α → ℝ} {q : ℕ}
    (hw : IsFractionalSetCoverOn 𝒰 𝒮 w) (hq : ∀ S ∈ 𝒮, #(S ∩ 𝒰) ≤ q) :
    ∃ 𝒞 ⊆ 𝒮, IsSetCoverOn 𝒰 𝒞 ∧
      (#𝒞 : ℝ) ≤ (harmonic q : ℝ) * fractionalCoverWeight 𝒮 w :=
  Finset.exists_setCover_card_le_harmonic_mul_of_inter_le hw hq

/-- Logarithmic corollary of **Theorem 2.1 (Lovász–Stein)** (`chain_covers.tex:254`):
an integral subcover of size at most `(1 + log q) · τ*`. -/
theorem lovasz_stein_fractional_cover_log {α : Type*} [DecidableEq α]
    {𝒰 : Finset α} {𝒮 : Finset (Finset α)} {w : Finset α → ℝ} {q : ℕ}
    (hw : IsFractionalSetCoverOn 𝒰 𝒮 w) (hq : ∀ S ∈ 𝒮, #(S ∩ 𝒰) ≤ q) :
    ∃ 𝒞 ⊆ 𝒮, IsSetCoverOn 𝒰 𝒞 ∧
      (#𝒞 : ℝ) ≤ (1 + Real.log q) * fractionalCoverWeight 𝒮 w :=
  Finset.exists_setCover_card_le_one_add_log_mul hw hq

/-! ### 2.2 Gap types, dense types, entropy identity, and Lemma 2.2 -/

/-- The number $T_{\mathbf{a}} = |\mathcal{P}_{\mathbf{a}}|$ of strict $r$-term chains in $B_n$
with gap vector `a` (`chain_covers.tex:266`). -/
def gapTypeCount (n : ℕ) {r : ℕ} (a : Fin (r + 1) → ℕ) : ℕ :=
  #(chainsOfGapVector n a)

lemma gapTypeCount_def (n : ℕ) {r : ℕ} (a : Fin (r + 1) → ℕ) :
    gapTypeCount n a = #(chainsOfGapVector n a) := by
  rfl

theorem gapTypeCount_eq_multinomial {n r : ℕ} {a : Fin (r + 1) → ℕ}
    (ha : IsAdmissibleGapVector n r a) :
    gapTypeCount n a = Nat.multinomial univ a :=
  ha.card_chainsOfGapVector_eq_multinomial

/-- The ratio $\rho(\mathbf{a}) = M(n, r) / \binom{n}{a_0, \ldots, a_r}$ (`chain_covers.tex:276`).
For every admissible gap vector `a`, this equals $M(n, r) / T_{\mathbf{a}}$. -/
noncomputable def gapRatio (n : ℕ) {r : ℕ} (a : Fin (r + 1) → ℕ) : ℝ :=
  (layeredMax n r : ℝ) / (Nat.multinomial univ a : ℝ)

lemma gapRatio_def (n : ℕ) {r : ℕ} (a : Fin (r + 1) → ℕ) :
    gapRatio n a = (layeredMax n r : ℝ) / (Nat.multinomial univ a : ℝ) := by
  rfl

theorem gapRatio_eq_div_gapTypeCount {n r : ℕ} {a : Fin (r + 1) → ℕ}
    (ha : IsAdmissibleGapVector n r a) :
    gapRatio n a = (layeredMax n r : ℝ) / (gapTypeCount n a : ℝ) := by
  rw [gapRatio_def, gapTypeCount_eq_multinomial ha]

theorem one_le_gapRatio {n r : ℕ} {a : Fin (r + 1) → ℕ}
    (ha : IsAdmissibleGapVector n r a) :
    1 ≤ gapRatio n a := by
  rw [gapRatio_def, one_le_div (Nat.cast_pos.mpr (Nat.multinomial_pos univ a))]
  exact Nat.cast_le.mpr (multinomial_le_layeredMax ha)

/-- Admissible gap vectors with $\rho(\mathbf{a}) \le A$ (`chain_covers.tex:433`). -/
noncomputable def denseGapTypesWithThreshold (n r : ℕ) (A : ℝ) : Finset (Fin (r + 1) → ℕ) :=
  @Finset.filter _ (fun a ↦ gapRatio n a ≤ A) (Classical.decPred _) (admissibleGapVectors n r)

lemma denseGapTypesWithThreshold_def (n r : ℕ) (A : ℝ) :
    denseGapTypesWithThreshold n r A =
      @Finset.filter _ (fun a ↦ gapRatio n a ≤ A) (Classical.decPred _)
        (admissibleGapVectors n r) := by
  rfl

@[simp]
theorem mem_denseGapTypesWithThreshold_iff {n r : ℕ} {A : ℝ} {a : Fin (r + 1) → ℕ} :
    a ∈ denseGapTypesWithThreshold n r A ↔ IsAdmissibleGapVector n r a ∧ gapRatio n a ≤ A := by
  simp [denseGapTypesWithThreshold]

/-- $D_{n,r}(A)$, the number of admissible gap vectors with $\rho(\mathbf{a}) \le A$
(`chain_covers.tex:433`). -/
noncomputable def denseGapTypeCount (n r : ℕ) (A : ℝ) : ℕ :=
  #(denseGapTypesWithThreshold n r A)

lemma denseGapTypeCount_def (n r : ℕ) (A : ℝ) :
    denseGapTypeCount n r A = #(denseGapTypesWithThreshold n r A) := by
  rfl

/-- An admissible gap vector `a` is *dense* if $\rho(\mathbf{a}) \le n^{r+2}$
(`chain_covers.tex:278-281`). -/
def IsDenseGapVector (n r : ℕ) (a : Fin (r + 1) → ℕ) : Prop :=
  IsAdmissibleGapVector n r a ∧ gapRatio n a ≤ (n : ℝ) ^ (r + 2)

lemma isDenseGapVector_def (n r : ℕ) (a : Fin (r + 1) → ℕ) :
    IsDenseGapVector n r a =
      (IsAdmissibleGapVector n r a ∧ gapRatio n a ≤ (n : ℝ) ^ (r + 2)) := by
  rfl

@[simp]
lemma isDenseGapVector_iff {n r : ℕ} {a : Fin (r + 1) → ℕ} :
    IsDenseGapVector n r a ↔
      IsAdmissibleGapVector n r a ∧ gapRatio n a ≤ (n : ℝ) ^ (r + 2) := by
  rfl

/-- An admissible gap vector `a` is *sparse* if $\rho(\mathbf{a}) > n^{r+2}$
(`chain_covers.tex:278-282`). -/
def IsSparseGapVector (n r : ℕ) (a : Fin (r + 1) → ℕ) : Prop :=
  IsAdmissibleGapVector n r a ∧ (n : ℝ) ^ (r + 2) < gapRatio n a

lemma isSparseGapVector_def (n r : ℕ) (a : Fin (r + 1) → ℕ) :
    IsSparseGapVector n r a =
      (IsAdmissibleGapVector n r a ∧ (n : ℝ) ^ (r + 2) < gapRatio n a) := by
  rfl

@[simp]
lemma isSparseGapVector_iff {n r : ℕ} {a : Fin (r + 1) → ℕ} :
    IsSparseGapVector n r a ↔
      IsAdmissibleGapVector n r a ∧ (n : ℝ) ^ (r + 2) < gapRatio n a := by
  rfl

/-- The `Finset` of dense admissible gap vectors for $(n, r)$ (`chain_covers.tex:278-281`). -/
noncomputable def denseGapTypes (n r : ℕ) : Finset (Fin (r + 1) → ℕ) :=
  denseGapTypesWithThreshold n r ((n : ℝ) ^ (r + 2))

lemma denseGapTypes_def (n r : ℕ) :
    denseGapTypes n r = denseGapTypesWithThreshold n r ((n : ℝ) ^ (r + 2)) := by
  rfl

@[simp]
theorem mem_denseGapTypes_iff {n r : ℕ} {a : Fin (r + 1) → ℕ} :
    a ∈ denseGapTypes n r ↔ IsDenseGapVector n r a := by
  simp [denseGapTypes, IsDenseGapVector]

/-- The `Finset` of sparse admissible gap vectors for $(n, r)$ (`chain_covers.tex:282`). -/
noncomputable def sparseGapTypes (n r : ℕ) : Finset (Fin (r + 1) → ℕ) :=
  @Finset.filter _ (fun a ↦ (n : ℝ) ^ (r + 2) < gapRatio n a) (Classical.decPred _)
    (admissibleGapVectors n r)

lemma sparseGapTypes_def (n r : ℕ) :
    sparseGapTypes n r =
      @Finset.filter _ (fun a ↦ (n : ℝ) ^ (r + 2) < gapRatio n a) (Classical.decPred _)
        (admissibleGapVectors n r) := by
  rfl

@[simp]
theorem mem_sparseGapTypes_iff {n r : ℕ} {a : Fin (r + 1) → ℕ} :
    a ∈ sparseGapTypes n r ↔ IsSparseGapVector n r a := by
  simp [sparseGapTypes, IsSparseGapVector]

/-- Shannon entropy $H(\mathbf{p}) = -\sum_{i=0}^r p_i \log p_i$ (`chain_covers.tex:300`). -/
noncomputable def shannonEntropy {r : ℕ} (p : Fin (r + 1) → ℝ) : ℝ :=
  -∑ i : Fin (r + 1), p i * Real.log (p i)

lemma shannonEntropy_def {r : ℕ} (p : Fin (r + 1) → ℝ) :
    shannonEntropy p = -∑ i : Fin (r + 1), p i * Real.log (p i) := by
  rfl

/-- Kullback–Leibler divergence $D(\mathbf{p} \| \mathbf{u}) = \sum_{i=0}^r p_i \log(p_i (r + 1))$
to the uniform distribution $\mathbf{u} = (1/(r + 1), \ldots, 1/(r + 1))$
(`chain_covers.tex:304-311`). -/
noncomputable def klDivergenceUniform {r : ℕ} (p : Fin (r + 1) → ℝ) : ℝ :=
  ∑ i : Fin (r + 1), p i * Real.log (p i * ((r + 1 : ℕ) : ℝ))

lemma klDivergenceUniform_def {r : ℕ} (p : Fin (r + 1) → ℝ) :
    klDivergenceUniform p = ∑ i : Fin (r + 1), p i * Real.log (p i * ((r + 1 : ℕ) : ℝ)) := by
  rfl

/-- Relative entropy identity (`chain_covers.tex:307-311`): for any positive probability vector
`p : Fin (r + 1) → ℝ` with `∑ i, p i = 1`,
$\log(r + 1) - H(\mathbf{p}) = D(\mathbf{p} \| \mathbf{u})$. -/
theorem log_sub_shannonEntropy_eq_klDivergenceUniform {r : ℕ} {p : Fin (r + 1) → ℝ}
    (hp : ∀ i : Fin (r + 1), 0 < p i) (hsum : ∑ i : Fin (r + 1), p i = 1) :
    Real.log ((r + 1 : ℕ) : ℝ) - shannonEntropy p = klDivergenceUniform p := by
  rw [shannonEntropy_def, klDivergenceUniform_def, sub_neg_eq_add]
  have hrpos : ((r + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
  have hsplit : (∑ i : Fin (r + 1), p i * Real.log (p i * ((r + 1 : ℕ) : ℝ))) =
      (∑ i : Fin (r + 1), p i * Real.log (p i)) +
        (∑ i : Fin (r + 1), p i) * Real.log ((r + 1 : ℕ) : ℝ) := by
    rw [sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [Real.log_mul (ne_of_gt (hp i)) hrpos]
    ring
  rw [hsplit, hsum, one_mul, add_comm]

/-! #### Elementary factorial-transfer proof of Lemma 2.2 -/

private lemma factorial_add_eq_mul_prod_range (m k : ℕ) :
    (m + k).factorial = m.factorial * ∏ t ∈ range k, (m + 1 + t) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, Nat.factorial_succ, ih, prod_range_succ]
    ring

private lemma exp_half_le_one_add {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (x / 2) ≤ 1 + x := by
  have h1x : 0 < 1 + x := by linarith
  have hexp_inv : (1 + x)⁻¹ ≤ Real.exp (-(x / (1 + x))) := by
    have h := Real.add_one_le_exp (-(x / (1 + x)))
    have heq : -(x / (1 + x)) + 1 = (1 + x)⁻¹ := by
      field_simp [ne_of_gt h1x]
      ring
    linarith
  rw [Real.exp_neg] at hexp_inv
  have hstep : Real.exp (x / (1 + x)) ≤ 1 + x :=
    (inv_le_inv₀ h1x (Real.exp_pos _)).mp hexp_inv
  have hhalf : x / 2 ≤ x / (1 + x) := by
    rw [div_le_div_iff₀ (by norm_num) h1x]
    nlinarith
  exact (Real.exp_le_exp.mpr hhalf).trans hstep

private lemma transfer_admissible {n r : ℕ} {a : Fin (r + 1) → ℕ}
    (ha : IsAdmissibleGapVector n r a) {i j : Fin (r + 1)} {k : ℕ}
    (hk : 1 ≤ k) (hdiff : a j + 2 * k ≤ a i) :
    IsAdmissibleGapVector n r (Function.update (Function.update a i (a i - k)) j (a j + k)) := by
  have hij : i ≠ j := by
    intro h
    subst h
    omega
  set a' := Function.update (Function.update a i (a i - k)) j (a j + k)
  have hai : a' i = a i - k := by
    simp [a', Function.update_of_ne hij]
  have haj : a' j = a j + k := by
    simp [a']
  have hother : ∀ l : Fin (r + 1), l ≠ i → l ≠ j → a' l = a l := fun l hli hlj ↦ by
    simp [a', Function.update_of_ne hlj, Function.update_of_ne hli]
  rw [isAdmissibleGapVector_iff]
  refine ⟨?_, ?_⟩
  · have hsum_a' : ∑ l : Fin (r + 1), a' l =
        a' j + (a' i + ∑ l ∈ (univ.erase j).erase i, a' l) := by
      rw [← sum_erase_add univ a' (mem_univ j), add_comm]
      congr 1
      have hi_mem : i ∈ univ.erase j := mem_erase.mpr ⟨hij, mem_univ i⟩
      rw [← sum_erase_add (univ.erase j) a' hi_mem, add_comm]
    have hsum_a : ∑ l : Fin (r + 1), a l =
        a j + (a i + ∑ l ∈ (univ.erase j).erase i, a l) := by
      rw [← sum_erase_add univ a (mem_univ j), add_comm]
      congr 1
      have hi_mem : i ∈ univ.erase j := mem_erase.mpr ⟨hij, mem_univ i⟩
      rw [← sum_erase_add (univ.erase j) a hi_mem, add_comm]
    have hrest : ∑ l ∈ (univ.erase j).erase i, a' l =
        ∑ l ∈ (univ.erase j).erase i, a l := by
      refine sum_congr rfl fun l hl ↦ ?_
      rw [mem_erase, mem_erase] at hl
      exact hother l hl.1 hl.2.1
    rw [hsum_a', hai, haj, hrest]
    have htot := ha.sum_eq
    rw [hsum_a] at htot
    omega
  · intro l hl0 hlr
    by_cases hlj : l = j
    · subst hlj
      rw [haj]
      omega
    · by_cases hli : l = i
      · subst hli
        rw [hai]
        omega
      · rw [hother l hli hlj]
        exact ha.one_le l hl0 hlr

private lemma multinomial_transfer_mul_eq {n r : ℕ} {a : Fin (r + 1) → ℕ}
    (ha : IsAdmissibleGapVector n r a) {i j : Fin (r + 1)} {k : ℕ}
    (hk : 1 ≤ k) (hdiff : a j + 2 * k ≤ a i) :
    (a i).factorial * (a j).factorial * Nat.multinomial univ a =
      (a i - k).factorial * (a j + k).factorial *
        Nat.multinomial univ (Function.update (Function.update a i (a i - k)) j (a j + k)) := by
  have hij : i ≠ j := by
    intro h
    subst h
    omega
  set a' := Function.update (Function.update a i (a i - k)) j (a j + k)
  have ha' : IsAdmissibleGapVector n r a' := transfer_admissible ha hk hdiff
  have hai : a' i = a i - k := by simp [a', Function.update_of_ne hij]
  have haj : a' j = a j + k := by simp [a']
  have hother : ∀ l : Fin (r + 1), l ≠ i → l ≠ j → a' l = a l := fun l hli hlj ↦ by
    simp [a', Function.update_of_ne hlj, Function.update_of_ne hli]
  have hi_mem : i ∈ univ.erase j := mem_erase.mpr ⟨hij, mem_univ i⟩
  have hprod_a : (∏ l : Fin (r + 1), (a l).factorial) =
      (a i).factorial * (a j).factorial *
        ∏ l ∈ (univ.erase j).erase i, (a l).factorial := by
    rw [← prod_erase_mul univ (fun l ↦ (a l).factorial) (mem_univ j),
      ← prod_erase_mul (univ.erase j) (fun l ↦ (a l).factorial) hi_mem]
    ring
  have hprod_a' : (∏ l : Fin (r + 1), (a' l).factorial) =
      (a i - k).factorial * (a j + k).factorial *
        ∏ l ∈ (univ.erase j).erase i, (a l).factorial := by
    rw [← prod_erase_mul univ (fun l ↦ (a' l).factorial) (mem_univ j),
      ← prod_erase_mul (univ.erase j) (fun l ↦ (a' l).factorial) hi_mem, hai, haj]
    have hrest : (∏ l ∈ (univ.erase j).erase i, (a' l).factorial) =
        ∏ l ∈ (univ.erase j).erase i, (a l).factorial := by
      refine prod_congr rfl fun l hl ↦ ?_
      rw [mem_erase, mem_erase] at hl
      rw [hother l hl.1 hl.2.1]
    rw [hrest]
    ring
  have hspec_a : (∏ l : Fin (r + 1), (a l).factorial) * Nat.multinomial univ a = n.factorial := by
    rw [Nat.multinomial_spec, ha.sum_eq]
  have hspec_a' :
      (∏ l : Fin (r + 1), (a' l).factorial) * Nat.multinomial univ a' = n.factorial := by
    rw [Nat.multinomial_spec, ha'.sum_eq]
  have heq := hspec_a.trans hspec_a'.symm
  rw [hprod_a, hprod_a'] at heq
  have hrest_pos : 0 < ∏ l ∈ (univ.erase j).erase i, (a l).factorial :=
    prod_pos fun l _ ↦ Nat.factorial_pos _
  have heq' : ((a i).factorial * (a j).factorial * Nat.multinomial univ a) *
      (∏ l ∈ (univ.erase j).erase i, (a l).factorial) =
      ((a i - k).factorial * (a j + k).factorial * Nat.multinomial univ a') *
        (∏ l ∈ (univ.erase j).erase i, (a l).factorial) := by
    linarith [heq]
  exact Nat.eq_of_mul_eq_mul_right hrest_pos heq'

private lemma denseGapVector_transfer_bound {n r : ℕ} (hn : 2 ≤ n)
    {a : Fin (r + 1) → ℕ} (ha : IsDenseGapVector n r a)
    {i j : Fin (r + 1)} {k : ℕ} (hk : 1 ≤ k) (hdiff : a j + 2 * k ≤ a i) :
    (k : ℝ) ≤ Real.sqrt (2 * ((r + 2 : ℕ) : ℝ) * (n : ℝ) * Real.log n) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hai_le : a i ≤ n := by
    rw [← ha.1.sum_eq]
    exact single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
  have hkn : (k : ℝ) / (n : ℝ) ≤ 1 := by
    rw [div_le_one hnpos]
    exact_mod_cast (show k ≤ n by omega)
  set a' := Function.update (Function.update a i (a i - k)) j (a j + k)
  have ha' : IsAdmissibleGapVector n r a' := transfer_admissible ha.1 hk hdiff
  have hmul := multinomial_transfer_mul_eq ha.1 hk hdiff
  have hfac_ratio : ((a i).factorial * (a j).factorial : ℝ) /
      ((a i - k).factorial * (a j + k).factorial : ℝ) ≤ (n : ℝ) ^ (r + 2) := by
    have hden1 : (0 : ℝ) < ((a i - k).factorial * (a j + k).factorial : ℝ) := by
      positivity
    have hden2 : (0 : ℝ) < (Nat.multinomial univ a : ℝ) :=
      Nat.cast_pos.mpr (Nat.multinomial_pos univ a)
    have hmulR : ((a i).factorial * (a j).factorial : ℝ) * (Nat.multinomial univ a : ℝ) =
        ((a i - k).factorial * (a j + k).factorial : ℝ) * (Nat.multinomial univ a' : ℝ) := by
      exact_mod_cast hmul
    have hratio_eq : ((a i).factorial * (a j).factorial : ℝ) /
        ((a i - k).factorial * (a j + k).factorial : ℝ) =
        (Nat.multinomial univ a' : ℝ) / (Nat.multinomial univ a : ℝ) := by
      rw [div_eq_div_iff (ne_of_gt hden1) (ne_of_gt hden2)]
      linarith
    rw [hratio_eq]
    have hle_max : (Nat.multinomial univ a' : ℝ) / (Nat.multinomial univ a : ℝ) ≤
        gapRatio n a := by
      rw [gapRatio_def]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (multinomial_le_layeredMax ha'))
        (le_of_lt hden2)
    exact hle_max.trans ha.2
  have hprod_eq : ((a i).factorial * (a j).factorial : ℝ) /
      ((a i - k).factorial * (a j + k).factorial : ℝ) =
      ∏ t ∈ range k, (((a i - k + 1 + t : ℕ) : ℝ) / ((a j + 1 + t : ℕ) : ℝ)) := by
    have h1 : (a i).factorial = (a i - k).factorial * ∏ t ∈ range k, (a i - k + 1 + t) := by
      have hsub : a i - k + k = a i := by omega
      simpa [hsub] using factorial_add_eq_mul_prod_range (a i - k) k
    have h2 : (a j + k).factorial = (a j).factorial * ∏ t ∈ range k, (a j + 1 + t) :=
      factorial_add_eq_mul_prod_range (a j) k
    rw [prod_div_distrib, h1, h2]
    push_cast
    have hne1 : ((a i - k).factorial : ℝ) ≠ 0 := by positivity
    have hne2 : ((a j).factorial : ℝ) ≠ 0 := by positivity
    have hne3 : (∏ t ∈ range k, (((a j : ℝ) + 1 + (t : ℝ)))) ≠ 0 := by
      refine prod_ne_zero_iff.mpr fun t _ ↦ by positivity
    field_simp [hne1, hne2, hne3]
  have hpow_le : (1 + (k : ℝ) / (n : ℝ)) ^ k ≤
      ∏ t ∈ range k, (((a i - k + 1 + t : ℕ) : ℝ) / ((a j + 1 + t : ℕ) : ℝ)) := by
    calc
      (1 + (k : ℝ) / (n : ℝ)) ^ k
          = ∏ _t ∈ range k, (1 + (k : ℝ) / (n : ℝ)) := by simp
      _ ≤ ∏ t ∈ range k, (((a i - k + 1 + t : ℕ) : ℝ) / ((a j + 1 + t : ℕ) : ℝ)) := by
            gcongr with t ht
            rw [mem_range] at ht
            have hden_pos : (0 : ℝ) < ((a j + 1 + t : ℕ) : ℝ) := by positivity
            have hden_le : ((a j + 1 + t : ℕ) : ℝ) ≤ (n : ℝ) := by
              exact_mod_cast (show a j + 1 + t ≤ n by omega)
            have hnum_ge : ((a j + 1 + t : ℕ) : ℝ) + (k : ℝ) ≤
                ((a i - k + 1 + t : ℕ) : ℝ) := by
              exact_mod_cast (show a j + 1 + t + k ≤ a i - k + 1 + t by omega)
            have h1 : 1 + (k : ℝ) / (n : ℝ) ≤ 1 + (k : ℝ) / ((a j + 1 + t : ℕ) : ℝ) := by
              gcongr
            have h2 : 1 + (k : ℝ) / ((a j + 1 + t : ℕ) : ℝ) =
                (((a j + 1 + t : ℕ) : ℝ) + (k : ℝ)) / ((a j + 1 + t : ℕ) : ℝ) := by
              field_simp [ne_of_gt hden_pos]
            have h3 : (((a j + 1 + t : ℕ) : ℝ) + (k : ℝ)) / ((a j + 1 + t : ℕ) : ℝ) ≤
                ((a i - k + 1 + t : ℕ) : ℝ) / ((a j + 1 + t : ℕ) : ℝ) :=
              div_le_div_of_nonneg_right hnum_ge (le_of_lt hden_pos)
            linarith
  have hexp_le : Real.exp ((k : ℝ) ^ 2 / (2 * (n : ℝ))) ≤ (n : ℝ) ^ (r + 2) := by
    have h1 : Real.exp ((k : ℝ) / (n : ℝ) / 2) ≤ 1 + (k : ℝ) / (n : ℝ) :=
      exp_half_le_one_add (by positivity) hkn
    have h2 : (Real.exp ((k : ℝ) / (n : ℝ) / 2)) ^ k ≤ (1 + (k : ℝ) / (n : ℝ)) ^ k :=
      pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) h1 k
    have h3 : (Real.exp ((k : ℝ) / (n : ℝ) / 2)) ^ k =
        Real.exp ((k : ℝ) ^ 2 / (2 * (n : ℝ))) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    linarith [hprod_eq, hfac_ratio, hpow_le, h2, h3]
  have hrhs_eq : (n : ℝ) ^ (r + 2) = Real.exp (((r + 2 : ℕ) : ℝ) * Real.log n) := by
    rw [Real.exp_nat_mul, Real.exp_log hnpos]
  rw [hrhs_eq, Real.exp_le_exp] at hexp_le
  have hsq : (k : ℝ) ^ 2 ≤ 2 * ((r + 2 : ℕ) : ℝ) * (n : ℝ) * Real.log n := by
    rw [div_le_iff₀ (by positivity)] at hexp_le
    linarith
  exact Real.le_sqrt_of_sq_le hsq

private lemma one_le_mul_log_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    (1 : ℝ) ≤ (n : ℝ) * Real.log n := by
  have hexp : Real.exp 1 < (2 : ℝ) ^ (2 : ℕ) := by
    have h := Real.exp_one_lt_d9
    norm_num at h ⊢
    linarith
  have hlog2 : (1 : ℝ) ≤ 2 * Real.log 2 := by
    have hlt : Real.log (Real.exp 1) < Real.log ((2 : ℝ) ^ (2 : ℕ)) :=
      Real.log_lt_log (Real.exp_pos 1) hexp
    rw [Real.log_exp, Real.log_pow] at hlt
    push_cast at hlt
    linarith
  have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_le : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) h2n
  have hlog2_nonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  nlinarith

/-- **Lemma 2.2 (Explicit form)** (`\label{lem:dense-general}`, `chain_covers.tex:286-291`):
for every fixed $r \ge 1$, there exists a constant $C > 0$ (depending only on $r$) such that
for all $n \ge 2$, the number of dense gap types is at most $C (n \log n)^{r/2}$. -/
theorem card_denseGapTypes_le (r : ℕ) (_hr : 1 ≤ r) :
    ∃ C > 0, ∀ n ≥ 2,
      (#(denseGapTypes n r) : ℝ) ≤ C * ((n : ℝ) * Real.log n) ^ ((r : ℝ) / 2) := by
  refine ⟨(4 * Real.sqrt (2 * ((r + 2 : ℕ) : ℝ)) + 5) ^ r, by positivity, fun n hn ↦ ?_⟩
  set R := Real.sqrt (2 * ((r + 2 : ℕ) : ℝ) * (n : ℝ) * Real.log n)
  set K := Nat.ceil (2 * R + 1)
  set c := n / (r + 1)
  have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  have hcoord : ∀ a ∈ denseGapTypes n r, ∀ i : Fin (r + 1), a i ∈ Finset.Icc (c - K) (c + K) := by
    intro a ha i
    have haD : IsDenseGapVector n r a := mem_denseGapTypes_iff.mp ha
    have hpair : ∀ p q : Fin (r + 1), (a p : ℝ) - (a q : ℝ) ≤ 2 * R + 1 := by
      intro p q
      by_cases hpq : a q ≤ a p
      · set k := (a p - a q) / 2
        by_cases hk0 : k = 0
        · have hle1 : a p - a q ≤ 1 := by omega
          have hcast : (a p : ℝ) - (a q : ℝ) ≤ 1 := by
            have : (a p : ℝ) ≤ (a q : ℝ) + 1 := by exact_mod_cast (show a p ≤ a q + 1 by omega)
            linarith
          linarith
        · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
          have hdiff : a q + 2 * k ≤ a p := by omega
          have hkR : (k : ℝ) ≤ R := denseGapVector_transfer_bound hn haD hk1 hdiff
          have hcast : (a p : ℝ) ≤ (a q : ℝ) + 2 * (k : ℝ) + 1 := by
            exact_mod_cast (show a p ≤ a q + 2 * k + 1 by omega)
          linarith
      · have hcast : (a p : ℝ) ≤ (a q : ℝ) := by exact_mod_cast (le_of_not_ge hpq)
        linarith
    have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
    have hsum_cast : (∑ j : Fin (r + 1), (a j : ℝ)) = (n : ℝ) := by
      exact_mod_cast haD.1.sum_eq
    have hupper : (a i : ℝ) - (n : ℝ) / ((r + 1 : ℕ) : ℝ) ≤ 2 * R + 1 := by
      have h1 : ∑ j : Fin (r + 1), ((a i : ℝ) - (a j : ℝ)) ≤
          ∑ _j : Fin (r + 1), (2 * R + 1) := sum_le_sum fun j _ ↦ hpair i j
      rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hsum_cast] at h1
      rw [sub_le_iff_le_add, ← mul_le_mul_iff_right₀ hr1_pos]
      have hmul : ((r + 1 : ℕ) : ℝ) * ((2 * R + 1) + (n : ℝ) / ((r + 1 : ℕ) : ℝ)) =
          ((r + 1 : ℕ) : ℝ) * (2 * R + 1) + (n : ℝ) := by
        field_simp [ne_of_gt hr1_pos]
      linarith
    have hlower : (n : ℝ) / ((r + 1 : ℕ) : ℝ) - (a i : ℝ) ≤ 2 * R + 1 := by
      have h1 : ∑ j : Fin (r + 1), ((a j : ℝ) - (a i : ℝ)) ≤
          ∑ _j : Fin (r + 1), (2 * R + 1) := sum_le_sum fun j _ ↦ hpair j i
      rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hsum_cast] at h1
      rw [sub_le_iff_le_add, ← mul_le_mul_iff_right₀ hr1_pos]
      have hmul : ((r + 1 : ℕ) : ℝ) * ((n : ℝ) / ((r + 1 : ℕ) : ℝ)) = (n : ℝ) := by
        field_simp [ne_of_gt hr1_pos]
      linarith
    have hc_le : (c : ℝ) ≤ (n : ℝ) / ((r + 1 : ℕ) : ℝ) := by
      rw [le_div_iff₀ hr1_pos]
      exact_mod_cast Nat.div_mul_le_self n (r + 1)
    have hlt_c1 : (n : ℝ) / ((r + 1 : ℕ) : ℝ) < (c : ℝ) + 1 := by
      rw [div_lt_iff₀ hr1_pos]
      have hdiv : n < (c + 1) * (r + 1) := by
        have h := Nat.lt_mul_div_succ n (Nat.succ_pos r)
        simpa [c, mul_comm] using h
      exact_mod_cast hdiv
    have hK_ge : 2 * R + 1 ≤ (K : ℝ) := Nat.le_ceil (2 * R + 1)
    rw [Finset.mem_Icc]
    constructor
    · have h1 : (c : ℝ) ≤ (a i : ℝ) + (K : ℝ) := by linarith
      have h2 : c ≤ a i + K := by exact_mod_cast h1
      omega
    · have h1 : (a i : ℝ) < (c : ℝ) + (K : ℝ) + 1 := by linarith
      have h2 : a i < c + K + 1 := by exact_mod_cast h1
      omega
  have hcard_le : #(denseGapTypes n r) ≤ (2 * K + 1) ^ r := by
    have hinj : #(denseGapTypes n r) ≤
        #(Fintype.piFinset fun _ : Fin r ↦ Finset.Icc (c - K) (c + K)) := by
      refine card_le_card_of_injOn (fun a j ↦ a j.succ) (fun a ha ↦ ?_) (fun a₁ ha₁ a₂ ha₂ h ↦ ?_)
      · rw [mem_coe, Fintype.mem_piFinset]
        intro j
        exact hcoord a ha j.succ
      · rw [mem_coe, mem_denseGapTypes_iff] at ha₁ ha₂
        have hs₁ := ha₁.1.sum_eq
        have hs₂ := ha₂.1.sum_eq
        rw [Fin.sum_univ_succ] at hs₁ hs₂
        have htail : ∀ j : Fin r, a₁ j.succ = a₂ j.succ := fun j ↦ congrFun h j
        have hsum_tail : ∑ j : Fin r, a₁ j.succ = ∑ j : Fin r, a₂ j.succ :=
          sum_congr rfl fun j _ ↦ htail j
        have h0 : a₁ 0 = a₂ 0 := by omega
        ext i
        refine Fin.cases h0 htail i
    have hpi : #(Fintype.piFinset fun _ : Fin r ↦ Finset.Icc (c - K) (c + K)) =
        (#(Finset.Icc (c - K) (c + K))) ^ r := by
      rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
    have hIcc : #(Finset.Icc (c - K) (c + K)) ≤ 2 * K + 1 := by
      rw [Nat.card_Icc]
      omega
    exact hinj.trans (hpi.le.trans (Nat.pow_le_pow_left hIcc r))
  have hK_lt : (K : ℝ) < 2 * R + 2 := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ 2 * R + 1 by linarith)
    linarith
  have h1_le_nlog : (1 : ℝ) ≤ (n : ℝ) * Real.log n := one_le_mul_log_of_two_le hn
  have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) * Real.log n) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt h1_le_nlog
  have hR_eq : R = Real.sqrt (2 * ((r + 2 : ℕ) : ℝ)) * Real.sqrt ((n : ℝ) * Real.log n) := by
    dsimp only [R]
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    ring
  have hbase : ((2 * K + 1 : ℕ) : ℝ) ≤
      (4 * Real.sqrt (2 * ((r + 2 : ℕ) : ℝ)) + 5) * Real.sqrt ((n : ℝ) * Real.log n) := by
    rw [hR_eq] at hK_lt
    push_cast at hK_lt ⊢
    nlinarith [Real.sqrt_nonneg (2 * ((r : ℝ) + 2))]
  have hpow : (((2 * K + 1 : ℕ) : ℝ)) ^ r ≤
      (4 * Real.sqrt (2 * ((r + 2 : ℕ) : ℝ)) + 5) ^ r *
        (Real.sqrt ((n : ℝ) * Real.log n)) ^ r := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hbase r
  have hsqrt_pow : (Real.sqrt ((n : ℝ) * Real.log n)) ^ r =
      ((n : ℝ) * Real.log n) ^ ((r : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    congr 1
    ring
  calc
    (#(denseGapTypes n r) : ℝ) ≤ (((2 * K + 1) ^ r : ℕ) : ℝ) := Nat.cast_le.mpr hcard_le
    _ = ((2 * K + 1 : ℕ) : ℝ) ^ r := by push_cast; rfl
    _ ≤ (4 * Real.sqrt (2 * ((r + 2 : ℕ) : ℝ)) + 5) ^ r *
          (Real.sqrt ((n : ℝ) * Real.log n)) ^ r := hpow
    _ = (4 * Real.sqrt (2 * ((r + 2 : ℕ) : ℝ)) + 5) ^ r *
          ((n : ℝ) * Real.log n) ^ ((r : ℝ) / 2) := by rw [hsqrt_pow]

/-- **Lemma 2.2 (Asymptotic `IsBigO` form)** (`\label{lem:dense-general}`,
`chain_covers.tex:286-291`): for every fixed $r \ge 1$, the number of dense gap types is
$O_r((n \log n)^{r/2})$. -/
theorem card_denseGapTypes_isBigO (r : ℕ) (hr : 1 ≤ r) :
    Asymptotics.IsBigO atTop (fun n : ℕ ↦ (#(denseGapTypes n r) : ℝ))
      (fun n : ℕ ↦ ((n : ℝ) * Real.log n) ^ ((r : ℝ) / 2)) := by
  rcases card_denseGapTypes_le r hr with ⟨C, _, hC⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩⟩
  have hnonneg : 0 ≤ ((n : ℝ) * Real.log n) ^ ((r : ℝ) / 2) := by
    have h1 := one_le_mul_log_of_two_le hn
    exact Real.rpow_nonneg (by linarith) _
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hnonneg]
  exact hC n hn

/-! ### 2.3 The uniform fractional cover on maximal chains -/

/-- The family of strict $r$-term chains in $B_n$ covered by the maximal chain
`maximalChainOfPerm π`. -/
def permTraceSet (n r : ℕ) (π : Equiv.Perm (Fin n)) :
    Finset (Finset (Finset (Fin n))) :=
  (strictChains n r).filter fun D ↦ ChainCovers (maximalChainOfPerm π) D

lemma permTraceSet_def (n r : ℕ) (π : Equiv.Perm (Fin n)) :
    permTraceSet n r π =
      (strictChains n r).filter fun D ↦ ChainCovers (maximalChainOfPerm π) D := by
  rfl

@[simp]
theorem mem_permTraceSet_iff {n r : ℕ} {π : Equiv.Perm (Fin n)}
    {D : Finset (Finset (Fin n))} :
    D ∈ permTraceSet n r π ↔ D ∈ strictChains n r ∧ ChainCovers (maximalChainOfPerm π) D := by
  simp [permTraceSet]

/-- The family $\mathcal{M}_n$ of all maximal chains of $B_n$ (`chain_covers.tex:350`). -/
def maximalChainFamily (n : ℕ) : Finset (Finset (Finset (Fin n))) :=
  univ.image (maximalChainOfPerm (n := n))

lemma maximalChainFamily_def (n : ℕ) :
    maximalChainFamily n = univ.image (maximalChainOfPerm (n := n)) := by
  rfl

/-- The family of trace sets `{D ∈ strictChains n r | ChainCovers (maximalChainOfPerm π) D}`
indexed by all permutations `π : Equiv.Perm (Fin n)`. -/
def permTraceFamily (n r : ℕ) : Finset (Finset (Finset (Finset (Fin n)))) :=
  univ.image (permTraceSet n r)

lemma permTraceFamily_def (n r : ℕ) :
    permTraceFamily n r = univ.image (permTraceSet n r) := by
  rfl

/-- The uniform fractional weight $w_C = M(n, r) / n!$ on maximal-chain trace sets
(`chain_covers.tex:352`). -/
noncomputable def uniformCoverWeight (n r : ℕ) :
    Finset (Finset (Finset (Fin n))) → ℝ :=
  fun _ ↦ (layeredMax n r : ℝ) / (n.factorial : ℝ)

lemma uniformCoverWeight_def (n r : ℕ) (S : Finset (Finset (Finset (Fin n)))) :
    uniformCoverWeight n r S = (layeredMax n r : ℝ) / (n.factorial : ℝ) := by
  rfl

/-- Distinct permutations determine distinct maximal chains in $B_n$. -/
theorem maximalChainOfPerm_injective (n : ℕ) :
    Function.Injective (maximalChainOfPerm (n := n)) := by
  intro π₁ π₂ h
  have hseg : ∀ k ≤ n, initialSegmentOfPerm π₁ k = initialSegmentOfPerm π₂ k := by
    intro k hk
    have hmem : initialSegmentOfPerm π₁ k ∈ maximalChainOfPerm π₂ := by
      rw [← h]
      exact initialSegmentOfPerm_mem_maximalChainOfPerm π₁ hk
    have heq := mem_maximalChainOfPerm_iff_eq_initialSegment.mp hmem
    rw [card_initialSegmentOfPerm π₁ hk] at heq
    exact heq.symm
  refine Equiv.ext fun i ↦ ?_
  have hi1 : i.1 + 1 ≤ n := i.isLt
  have hi0 : i.1 ≤ n := le_of_lt i.isLt
  have hmem₁ : π₁ i ∈ initialSegmentOfPerm π₁ (i.1 + 1) := by
    rw [mem_initialSegmentOfPerm_iff, Equiv.symm_apply_apply]
    exact Nat.lt_succ_self i.1
  have hnot₁ : π₁ i ∉ initialSegmentOfPerm π₁ i.1 := by
    rw [mem_initialSegmentOfPerm_iff, Equiv.symm_apply_apply]
    exact lt_irrefl i.1
  rw [hseg (i.1 + 1) hi1] at hmem₁
  rw [hseg i.1 hi0] at hnot₁
  rw [mem_initialSegmentOfPerm_iff] at hmem₁ hnot₁
  have heq_idx : π₂.symm (π₁ i) = i := Fin.ext (by omega)
  have happ := congrArg π₂ heq_idx
  simpa using happ

/-- For $1 \le r \le n + 1$, the union of all strict $r$-term chains covered by
`maximalChainOfPerm π` recovers `maximalChainOfPerm π`. -/
theorem biUnion_permTraceSet_eq_maximalChainOfPerm {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n + 1)
    (π : Equiv.Perm (Fin n)) :
    (permTraceSet n r π).biUnion id = maximalChainOfPerm π := by
  ext A
  simp only [mem_biUnion, id_eq, mem_permTraceSet_iff, chainCovers_iff]
  constructor
  · rintro ⟨D, ⟨_, hcov⟩, hAD⟩
    exact hcov hAD
  · intro hA
    have hcard_erase : #((maximalChainOfPerm π).erase A) = n := by
      rw [card_erase_of_mem hA, card_maximalChainOfPerm]
      omega
    have hle : r - 1 ≤ #((maximalChainOfPerm π).erase A) := by omega
    rcases exists_subset_card_eq hle with ⟨E, hEsub, hEcard⟩
    have hAnotE : A ∉ E := fun hmem ↦ (mem_erase.mp (hEsub hmem)).1 rfl
    refine ⟨insert A E, ⟨?_, ?_⟩, mem_insert_self A E⟩
    · rw [mem_strictChains_iff]
      have hsub : insert A E ⊆ maximalChainOfPerm π :=
        insert_subset_iff.mpr ⟨hA, hEsub.trans (erase_subset A _)⟩
      refine ⟨(isBooleanChain_maximalChainOfPerm π).subset hsub, ?_⟩
      rw [card_insert_of_notMem hAnotE, hEcard]
      omega
    · exact insert_subset_iff.mpr ⟨hA, hEsub.trans (erase_subset A _)⟩

/-- For $1 \le r \le n + 1$, distinct permutations have distinct $r$-chain trace sets. -/
theorem permTraceSet_injective {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n + 1) :
    Function.Injective (permTraceSet n r) := by
  intro π₁ π₂ h
  apply maximalChainOfPerm_injective n
  rw [← biUnion_permTraceSet_eq_maximalChainOfPerm hr1 hrn π₁,
    ← biUnion_permTraceSet_eq_maximalChainOfPerm hr1 hrn π₂, h]

/-- $|\mathcal{M}_n| = n!$ (`chain_covers.tex:350`). -/
theorem card_maximalChainFamily_eq_factorial (n : ℕ) :
    #(maximalChainFamily n) = n.factorial := by
  rw [maximalChainFamily_def, card_image_of_injective _ (maximalChainOfPerm_injective n),
    card_univ, Fintype.card_perm, Fintype.card_fin]

/-- For $1 \le r \le n + 1$, the trace family `permTraceFamily n r` has cardinality $n!$. -/
theorem card_permTraceFamily_eq_factorial {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n + 1) :
    #(permTraceFamily n r) = n.factorial := by
  rw [permTraceFamily_def, card_image_of_injective _ (permTraceSet_injective hr1 hrn),
    card_univ, Fintype.card_perm, Fintype.card_fin]

/-- For any balanced admissible gap vector `m` attaining $M(n, r)$, the uniform weight
$M(n, r) / n!$ equals $(m_0! \cdots m_r!)^{-1}$ (`chain_covers.tex:352`). -/
theorem uniformCoverWeight_eq_inv_prod_factorial {n r : ℕ} {m : Fin (r + 1) → ℕ}
    (hm : IsAdmissibleGapVector n r m) (hmax : Nat.multinomial univ m = layeredMax n r)
    (S : Finset (Finset (Finset (Fin n)))) :
    uniformCoverWeight n r S = (∏ i : Fin (r + 1), ((m i).factorial : ℝ))⁻¹ := by
  rw [uniformCoverWeight_def, ← hmax]
  have hspec : (∏ i : Fin (r + 1), (m i).factorial) * Nat.multinomial univ m = n.factorial := by
    rw [Nat.multinomial_spec, hm.sum_eq]
  have hspecR : (∏ i : Fin (r + 1), ((m i).factorial : ℝ)) * (Nat.multinomial univ m : ℝ) =
      (n.factorial : ℝ) := by
    exact_mod_cast hspec
  have hfac_ne : (∏ i : Fin (r + 1), ((m i).factorial : ℝ)) ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hnf_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [div_eq_iff hnf_ne, ← hspecR]
  field_simp [hfac_ne]

/-- The total weight of the uniform fractional cover is $M(n, r)$ (`chain_covers.tex:354-359`). -/
theorem fractionalCoverWeight_uniformCoverWeight {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n + 1) :
    fractionalCoverWeight (permTraceFamily n r) (uniformCoverWeight n r) =
      (layeredMax n r : ℝ) := by
  rw [fractionalCoverWeight_def]
  simp only [uniformCoverWeight_def, sum_const, card_permTraceFamily_eq_factorial hr1 hrn,
    nsmul_eq_mul]
  have hnf_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hnf_ne]

/-- For every admissible gap vector `a` and every `D ∈ chainsOfGapVector n a`, the total fractional
weight covering `D` is $\frac{a_0! \cdots a_r!}{n!} M(n, r) = \rho(\mathbf{a})$
(`chain_covers.tex:361-368`). -/
theorem sum_uniformCoverWeight_covering_eq_gapRatio {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n + 1)
    {a : Fin (r + 1) → ℕ} (ha : IsAdmissibleGapVector n r a)
    {D : Finset (Finset (Fin n))} (hD : D ∈ chainsOfGapVector n a) :
    (∑ S ∈ permTraceFamily n r with D ∈ S, uniformCoverWeight n r S) = gapRatio n a := by
  have hfilt : (permTraceFamily n r).filter (fun S ↦ D ∈ S) =
      (univ.filter fun π : Equiv.Perm (Fin n) ↦ ChainCovers (maximalChainOfPerm π) D).image
        (permTraceSet n r) := by
    ext S
    simp only [mem_filter, permTraceFamily_def, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨⟨π, rfl⟩, hDS⟩
      exact ⟨π, (mem_permTraceSet_iff.mp hDS).2, rfl⟩
    · rintro ⟨π, hcov, rfl⟩
      exact ⟨⟨π, rfl⟩, mem_permTraceSet_iff.mpr
        ⟨chainsOfGapVector_subset_strictChains n a hD, hcov⟩⟩
  rw [hfilt]
  simp only [uniformCoverWeight_def, sum_const,
    card_image_of_injective _ (permTraceSet_injective hr1 hrn),
    ha.card_perms_covering_eq_prod_factorial hD, nsmul_eq_mul]
  rw [gapRatio_def]
  have hspec : (∏ i : Fin (r + 1), (a i).factorial) * Nat.multinomial univ a = n.factorial := by
    rw [Nat.multinomial_spec, ha.sum_eq]
  have hspecR : ((∏ i : Fin (r + 1), (a i).factorial : ℕ) : ℝ) * (Nat.multinomial univ a : ℝ) =
      (n.factorial : ℝ) := by
    exact_mod_cast hspec
  have hnf_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hm_ne : (Nat.multinomial univ a : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt (Nat.multinomial_pos univ a))
  rw [mul_div_assoc', div_eq_div_iff hnf_ne hm_ne]
  linarith [congrArg (fun x : ℝ ↦ (layeredMax n r : ℝ) * x) hspecR]

/-- For $1 \le r \le n + 1$, the uniform weighting on `permTraceFamily n r` is a fractional set
cover of `strictChains n r` (`chain_covers.tex:361-383`). -/
theorem isFractionalSetCoverOn_strictChains_uniformCoverWeight {n r : ℕ}
    (hr1 : 1 ≤ r) (hrn : r ≤ n + 1) :
    IsFractionalSetCoverOn (strictChains n r) (permTraceFamily n r) (uniformCoverWeight n r) := by
  rw [isFractionalSetCoverOn_iff]
  refine ⟨fun _ _ ↦ by rw [uniformCoverWeight_def]; positivity, fun D hD ↦ ?_⟩
  rw [strictChains_eq_biUnion_chainsOfGapVector] at hD
  rcases mem_biUnion.mp hD with ⟨a, ha, hDa⟩
  have ha' := mem_admissibleGapVectors_iff.mp ha
  rw [sum_uniformCoverWeight_covering_eq_gapRatio hr1 hrn ha' hDa]
  exact one_le_gapRatio ha'

/-! ### 2.4 & 2.5 Variable-r dense–sparse bound, uniform rounding, and Theorem 1.4 -/

private lemma card_inter_biUnion_chainsOfGapVector_le {n r : ℕ}
    {G : Finset (Fin (r + 1) → ℕ)} (hG : G ⊆ admissibleGapVectors n r)
    (π : Equiv.Perm (Fin n)) :
    #(permTraceSet n r π ∩ G.biUnion (chainsOfGapVector n)) ≤ #G := by
  have hsub : permTraceSet n r π ∩ G.biUnion (chainsOfGapVector n) ⊆
      G.image (fun a ↦ chainOfPermGapVector a π) := by
    intro D hD
    rw [mem_inter, mem_permTraceSet_iff, mem_biUnion] at hD
    rcases hD with ⟨⟨_, hcov⟩, ⟨a, haG, hDa⟩⟩
    have ha : IsAdmissibleGapVector n r a := mem_admissibleGapVectors_iff.mp (hG haG)
    have heq := (ha.chainCovers_maximalChainOfPerm_iff_eq_chainOfPermGapVector hDa π).mp hcov
    exact mem_image.mpr ⟨a, haG, heq⟩
  exact (card_le_card hsub).trans card_image_le

/-- **Variable-$r$ dense–sparse threshold bound** (`chain_covers.tex:433-438`):
for $1 \le r \le n + 1$ and any threshold $A > 0$, rounding the fractional cover on the
$D_{n,r}(A)$ gap types with $\rho(\mathbf{a}) \le A$ and covering all remaining strict $r$-chains
individually yields
$$N(n, r) \le M(n, r) H_{D_{n,r}(A)} + \frac{\binom{n+1}{r}}{A} M(n, r).$$ -/
theorem chainCoverNumber_le_harmonic_dense_add_sparse {n r : ℕ}
    (hr1 : 1 ≤ r) (hrn : r ≤ n + 1) {A : ℝ} (hA : 0 < A) :
    (chainCoverNumber n r : ℝ) ≤
      (layeredMax n r : ℝ) * (harmonic (denseGapTypeCount n r A) : ℝ) +
        (((n + 1).choose r : ℕ) : ℝ) / A * (layeredMax n r : ℝ) := by
  set G := denseGapTypesWithThreshold n r A
  set Gc := admissibleGapVectors n r \ G
  set 𝒰_d := G.biUnion (chainsOfGapVector n)
  set 𝒰_s := Gc.biUnion (chainsOfGapVector n)
  have hGsub : G ⊆ admissibleGapVectors n r := filter_subset _ _
  have h𝒰d_sub : 𝒰_d ⊆ strictChains n r := by
    intro D hD
    rcases mem_biUnion.mp hD with ⟨a, _, hDa⟩
    exact chainsOfGapVector_subset_strictChains n a hDa
  have h𝒰s_sub : 𝒰_s ⊆ strictChains n r := by
    intro D hD
    rcases mem_biUnion.mp hD with ⟨a, _, hDa⟩
    exact chainsOfGapVector_subset_strictChains n a hDa
  have hfrac : IsFractionalSetCoverOn 𝒰_d (permTraceFamily n r) (uniformCoverWeight n r) :=
    (isFractionalSetCoverOn_strictChains_uniformCoverWeight hr1 hrn).mono h𝒰d_sub
  have hinter : ∀ S ∈ permTraceFamily n r, #(S ∩ 𝒰_d) ≤ denseGapTypeCount n r A := by
    intro S hS
    rcases mem_image.mp hS with ⟨π, _, rfl⟩
    rw [denseGapTypeCount_def]
    exact card_inter_biUnion_chainsOfGapVector_le hGsub π
  rcases lovasz_stein_fractional_cover_of_inter_le hfrac hinter with ⟨𝒞, h𝒞sub, h𝒞cov, h𝒞card⟩
  rw [fractionalCoverWeight_uniformCoverWeight hr1 hrn] at h𝒞card
  set 𝒞_chains : Finset (Finset (Finset (Fin n))) := 𝒞.image (fun S ↦ S.biUnion id)
  have hcover : IsChainCover n r (𝒞_chains ∪ 𝒰_s) := by
    rw [isChainCover_iff]
    refine ⟨?_, ?_⟩
    · intro C hC
      rcases mem_union.mp hC with hCd | hCs
      · rcases mem_image.mp hCd with ⟨S, hS, rfl⟩
        rcases mem_image.mp (h𝒞sub hS) with ⟨π, _, rfl⟩
        rw [biUnion_permTraceSet_eq_maximalChainOfPerm hr1 hrn π]
        exact isBooleanChain_maximalChainOfPerm π
      · exact (mem_strictChains_iff.mp (h𝒰s_sub hCs)).1
    · intro D hD
      rw [strictChains_eq_biUnion_chainsOfGapVector] at hD
      rcases mem_biUnion.mp hD with ⟨a, ha, hDa⟩
      by_cases haG : a ∈ G
      · have hDd : D ∈ 𝒰_d := mem_biUnion.mpr ⟨a, haG, hDa⟩
        rcases (isSetCoverOn_iff.mp h𝒞cov) D hDd with ⟨S, hS, hDS⟩
        refine ⟨S.biUnion id, mem_union_left _ (mem_image_of_mem _ hS), ?_⟩
        rw [chainCovers_iff]
        intro X hXD
        exact mem_biUnion.mpr ⟨D, hDS, hXD⟩
      · have hDs : D ∈ 𝒰_s := mem_biUnion.mpr ⟨a, Finset.mem_sdiff.mpr ⟨ha, haG⟩, hDa⟩
        exact ⟨D, mem_union_right _ hDs, chainCovers_refl D⟩
  have hN_le : (chainCoverNumber n r : ℝ) ≤ (#𝒞 : ℝ) + (#𝒰_s : ℝ) := by
    have h1 : chainCoverNumber n r ≤ #(𝒞_chains ∪ 𝒰_s) :=
      chainCoverNumber_le_of_isChainCover hcover
    have h2 : #(𝒞_chains ∪ 𝒰_s) ≤ #𝒞_chains + #𝒰_s := card_union_le _ _
    have h3 : #𝒞_chains ≤ #𝒞 := card_image_le
    exact_mod_cast h1.trans (h2.trans (Nat.add_le_add_right h3 _))
  have hsparse : (#𝒰_s : ℝ) ≤ (((n + 1).choose r : ℕ) : ℝ) / A * (layeredMax n r : ℝ) := by
    have h1 : (#𝒰_s : ℝ) ≤ ∑ a ∈ Gc, (#(chainsOfGapVector n a) : ℝ) := by
      exact_mod_cast card_biUnion_le
    have h2 : (∑ a ∈ Gc, (#(chainsOfGapVector n a) : ℝ)) ≤
        ∑ _a ∈ Gc, (layeredMax n r : ℝ) / A := by
      refine sum_le_sum fun a ha ↦ ?_
      rw [Finset.mem_sdiff] at ha
      have ha_adm : IsAdmissibleGapVector n r a := mem_admissibleGapVectors_iff.mp ha.1
      have hgt : A < gapRatio n a := by
        by_contra hle
        exact ha.2 (mem_denseGapTypesWithThreshold_iff.mpr ⟨ha_adm, le_of_not_gt hle⟩)
      rw [ha_adm.card_chainsOfGapVector_eq_multinomial]
      rw [gapRatio_def, lt_div_iff₀ (Nat.cast_pos.mpr (Nat.multinomial_pos univ a))] at hgt
      rw [le_div_iff₀ hA]
      linarith
    have h3 : (∑ _a ∈ Gc, (layeredMax n r : ℝ) / A) = (#Gc : ℝ) * ((layeredMax n r : ℝ) / A) := by
      rw [sum_const, nsmul_eq_mul]
    have hGc_le : (#Gc : ℝ) ≤ (((n + 1).choose r : ℕ) : ℝ) := by
      exact_mod_cast (card_le_card sdiff_subset).trans (card_admissibleGapVectors_le_choose n r)
    have h4 : (#Gc : ℝ) * ((layeredMax n r : ℝ) / A) ≤
        (((n + 1).choose r : ℕ) : ℝ) * ((layeredMax n r : ℝ) / A) :=
      mul_le_mul_of_nonneg_right hGc_le (by positivity)
    calc
      (#𝒰_s : ℝ) ≤ (((n + 1).choose r : ℕ) : ℝ) * ((layeredMax n r : ℝ) / A) :=
        h1.trans (h2.trans (h3.le.trans h4))
      _ = (((n + 1).choose r : ℕ) : ℝ) / A * (layeredMax n r : ℝ) := by ring
  linarith [hN_le, h𝒞card, hsparse]

/-- **Uniform Lovász–Stein bound** (`chain_covers.tex:167, 424`): for arbitrary
$1 \le r \le n + 1$, $N(n, r) \le M(n, r) H_{\binom{n+1}{r}}$. -/
theorem chainCoverNumber_le_layeredMax_mul_harmonic_choose {n r : ℕ}
    (hr1 : 1 ≤ r) (hrn : r ≤ n + 1) :
    (chainCoverNumber n r : ℝ) ≤
      (layeredMax n r : ℝ) * (harmonic ((n + 1).choose r) : ℝ) := by
  have hfrac := isFractionalSetCoverOn_strictChains_uniformCoverWeight hr1 hrn
  have hinter : ∀ S ∈ permTraceFamily n r,
      #(S ∩ strictChains n r) ≤ (n + 1).choose r := by
    intro S hS
    rcases mem_image.mp hS with ⟨π, _, rfl⟩
    rw [strictChains_eq_biUnion_chainsOfGapVector]
    exact (card_inter_biUnion_chainsOfGapVector_le Subset.rfl π).trans
      (card_admissibleGapVectors_le_choose n r)
  rcases lovasz_stein_fractional_cover_of_inter_le hfrac hinter with ⟨𝒞, h𝒞sub, h𝒞cov, h𝒞card⟩
  rw [fractionalCoverWeight_uniformCoverWeight hr1 hrn] at h𝒞card
  set 𝒞_chains : Finset (Finset (Finset (Fin n))) := 𝒞.image (fun S ↦ S.biUnion id)
  have hcover : IsChainCover n r 𝒞_chains := by
    rw [isChainCover_iff]
    refine ⟨?_, ?_⟩
    · intro C hC
      rcases mem_image.mp hC with ⟨S, hS, rfl⟩
      rcases mem_image.mp (h𝒞sub hS) with ⟨π, _, rfl⟩
      rw [biUnion_permTraceSet_eq_maximalChainOfPerm hr1 hrn π]
      exact isBooleanChain_maximalChainOfPerm π
    · intro D hD
      rcases (isSetCoverOn_iff.mp h𝒞cov) D hD with ⟨S, hS, hDS⟩
      refine ⟨S.biUnion id, mem_image_of_mem _ hS, ?_⟩
      rw [chainCovers_iff]
      intro X hXD
      exact mem_biUnion.mpr ⟨D, hDS, hXD⟩
  have hN_le : (chainCoverNumber n r : ℝ) ≤ (#𝒞 : ℝ) := by
    exact_mod_cast (chainCoverNumber_le_of_isChainCover hcover).trans card_image_le
  linarith [hN_le, h𝒞card]

/-- **Uniform logarithmic bound** (`chain_covers.tex:168, 425`): for arbitrary
$1 \le r \le n + 1$, $N(n, r) \le M(n, r) \left(1 + \log \binom{n+1}{r}\right)$. -/
theorem chainCoverNumber_le_layeredMax_mul_one_add_log_choose {n r : ℕ}
    (hr1 : 1 ≤ r) (hrn : r ≤ n + 1) :
    (chainCoverNumber n r : ℝ) ≤
      (layeredMax n r : ℝ) * (1 + Real.log (((n + 1).choose r : ℕ) : ℝ)) := by
  have h1 := chainCoverNumber_le_layeredMax_mul_harmonic_choose hr1 hrn
  have h2 := harmonic_le_one_add_log ((n + 1).choose r)
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))

/-- **Explicit uniform entropy-style bound** (`chain_covers.tex:429`): for arbitrary
$1 \le r \le n + 1$, $N(n, r) \le M(n, r)\left(1 + r \log \frac{e(n + 1)}{r}\right)$. -/
theorem chainCoverNumber_le_layeredMax_mul_one_add_mul_log {n r : ℕ}
    (hr1 : 1 ≤ r) (hrn : r ≤ n + 1) :
    (chainCoverNumber n r : ℝ) ≤
      (layeredMax n r : ℝ) *
        (1 + (r : ℝ) * Real.log (Real.exp 1 * ((n + 1 : ℕ) : ℝ) / (r : ℝ))) := by
  have h1 := chainCoverNumber_le_layeredMax_mul_one_add_log_choose hr1 hrn
  have hchoose_pos : (0 : ℝ) < (((n + 1).choose r : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hrn)
  have hchoose_le : (((n + 1).choose r : ℕ) : ℝ) ≤
      (Real.exp 1 * ((n + 1 : ℕ) : ℝ) / (r : ℝ)) ^ r := by
    have hdesc : (((n + 1).choose r : ℕ) : ℝ) * (r.factorial : ℝ) ≤
        ((n + 1 : ℕ) : ℝ) ^ r := by
      have hnat : (n + 1).choose r * r.factorial = (n + 1).descFactorial r := by
        rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
      have hpow : (n + 1).descFactorial r ≤ (n + 1) ^ r := Nat.descFactorial_le_pow (n + 1) r
      exact_mod_cast hnat.le.trans hpow
    have hpow_fac : (r : ℝ) ^ r / (r.factorial : ℝ) ≤ (Real.exp 1) ^ r := by
      rw [← Real.exp_nat_mul, mul_one]
      exact Real.pow_div_factorial_le_exp (r : ℝ) (Nat.cast_nonneg r) r
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
    have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
    calc
      (((n + 1).choose r : ℕ) : ℝ)
          ≤ ((n + 1 : ℕ) : ℝ) ^ r / (r.factorial : ℝ) := (le_div_iff₀ hfac_pos).mpr hdesc
      _ = (((n + 1 : ℕ) : ℝ) / (r : ℝ)) ^ r * ((r : ℝ) ^ r / (r.factorial : ℝ)) := by
            rw [div_pow]
            field_simp [ne_of_gt hr_pos, ne_of_gt hfac_pos]
      _ ≤ (((n + 1 : ℕ) : ℝ) / (r : ℝ)) ^ r * (Real.exp 1) ^ r :=
            mul_le_mul_of_nonneg_left hpow_fac (by positivity)
      _ = (Real.exp 1 * ((n + 1 : ℕ) : ℝ) / (r : ℝ)) ^ r := by
            rw [← mul_pow]
            congr 1
            ring
  have hlog_le : Real.log (((n + 1).choose r : ℕ) : ℝ) ≤
      (r : ℝ) * Real.log (Real.exp 1 * ((n + 1 : ℕ) : ℝ) / (r : ℝ)) := by
    have h := Real.log_le_log hchoose_pos hchoose_le
    rwa [Real.log_pow] at h
  exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))

private lemma tendsto_log_log_div_log :
    Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) atTop (𝓝 0) := by
  have hlog_atTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsqrt_atTop : Tendsto (fun n : ℕ ↦ Real.sqrt (Real.log (n : ℝ))) atTop atTop :=
    (Filter.tendsto_atTop_atTop.mpr fun b ↦
      ⟨max b 0 ^ 2, fun x hx ↦ by
        have h1 : max b 0 ≤ Real.sqrt x := by
          rw [← Real.sqrt_sq (le_max_right b 0)]
          exact Real.sqrt_le_sqrt hx
        exact (le_max_left b 0).trans h1⟩).comp hlog_atTop
  have hupper : Tendsto (fun n : ℕ ↦ 2 / Real.sqrt (Real.log (n : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsqrt_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [hlog_atTop.eventually_ge_atTop (1 : ℝ)] with n hn
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    exact div_nonneg (Real.log_nonneg hn) (le_of_lt hlog_pos)
  · filter_upwards [hlog_atTop.eventually_ge_atTop (1 : ℝ)] with n hn
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    have hsqrt_pos : 0 < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_pos.mpr hlog_pos
    have h1 : Real.log (Real.sqrt (Real.log (n : ℝ))) ≤ Real.sqrt (Real.log (n : ℝ)) - 1 :=
      Real.log_le_sub_one_of_pos hsqrt_pos
    rw [Real.log_sqrt (le_of_lt hlog_pos)] at h1
    have h2 : Real.log (Real.log (n : ℝ)) ≤ 2 * Real.sqrt (Real.log (n : ℝ)) := by linarith
    rw [div_le_div_iff₀ hlog_pos hsqrt_pos]
    have hsq : Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ)) = Real.log (n : ℝ) :=
      Real.mul_self_sqrt (le_of_lt hlog_pos)
    nlinarith

/-- **Theorem 1.4 (Fixed chain length)** (`\label{thm:fixed-r}`,
`chain_covers.tex:158-164, 385-418`):
for every fixed $r \ge 1$, there exists a sequence $\varepsilon : \mathbb{N} \to \mathbb{R}$ with
$\varepsilon(n) \to 0$ as $n \to \infty$ such that for all $n \ge \max(r, 2)$,
$$N(n, r) \le \left(\frac{r}{2} + \varepsilon(n)\right) \log n \cdot M(n, r).$$
(The condition $n \ge 2$ excludes only the degenerate case $(n, r) = (1, 1)$ where $\log 1 = 0$.) -/
theorem chainCoverNumber_fixed_length_upper_bound (r : ℕ) (hr : 1 ≤ r) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ n : ℕ, max r 2 ≤ n →
        (chainCoverNumber n r : ℝ) ≤
          ((r : ℝ) / 2 + ε n) * Real.log n * (layeredMax n r : ℝ) := by
  rcases card_denseGapTypes_le r hr with ⟨C, hCpos, hC⟩
  set C' := max C 1
  have hC'_ge : 1 ≤ C' := le_max_right C 1
  have hC'_pos : 0 < C' := by linarith
  let ε : ℕ → ℝ := fun n ↦
    (1 + Real.log C' + ((r : ℝ) / 2) * Real.log (Real.log (n : ℝ)) +
      (2 : ℝ) ^ r / (n : ℝ) ^ 2) / Real.log (n : ℝ)
  refine ⟨ε, ?_, ?_⟩
  · have hlog_atTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun n : ℕ ↦ (1 + Real.log C') / Real.log (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlog_atTop
    have h2 : Tendsto
        (fun n : ℕ ↦ ((r : ℝ) / 2) * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)))
        atTop (𝓝 0) := by
      simpa using tendsto_log_log_div_log.const_mul ((r : ℝ) / 2)
    have hnsq : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
    have h3 : Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ r / (n : ℝ) ^ 2) / Real.log (n : ℝ)) atTop (𝓝 0) := by
      have hnum : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ r / (n : ℝ) ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hnsq
      have hinv : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hlog_atTop
      simpa [div_eq_mul_inv] using hnum.mul hinv
    have hsum : Tendsto (fun n : ℕ ↦
        (1 + Real.log C') / Real.log (n : ℝ) +
          ((r : ℝ) / 2) * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) +
          ((2 : ℝ) ^ r / (n : ℝ) ^ 2) / Real.log (n : ℝ)) atTop (𝓝 0) := by
      simpa using (h1.add h2).add h3
    refine hsum.congr fun n ↦ ?_
    dsimp only [ε]
    ring
  · intro n hn
    have hnr : r ≤ n := le_trans (le_max_left r 2) hn
    have hn2 : 2 ≤ n := le_trans (le_max_right r 2) hn
    have hrn : r ≤ n + 1 := Nat.le_succ_of_le hnr
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have h1_le_nlog : (1 : ℝ) ≤ (n : ℝ) * Real.log n := one_le_mul_log_of_two_le hn2
    have hA_pos : (0 : ℝ) < (n : ℝ) ^ (r + 2) := by positivity
    have hmain := chainCoverNumber_le_harmonic_dense_add_sparse hr hrn hA_pos
    have hd_eq : denseGapTypeCount n r ((n : ℝ) ^ (r + 2)) = #(denseGapTypes n r) := rfl
    rw [hd_eq] at hmain
    have hd_le : (#(denseGapTypes n r) : ℝ) ≤
        C' * ((n : ℝ) * Real.log n) ^ ((r : ℝ) / 2) := by
      refine (hC n hn2).trans ?_
      exact mul_le_mul_of_nonneg_right (le_max_left C 1)
        (Real.rpow_nonneg (by linarith) _)
    have hharm_le : (harmonic (#(denseGapTypes n r)) : ℝ) ≤
        1 + Real.log C' + ((r : ℝ) / 2) * (Real.log (n : ℝ) + Real.log (Real.log (n : ℝ))) := by
      have hlog_rhs : Real.log (C' * ((n : ℝ) * Real.log n) ^ ((r : ℝ) / 2)) =
          Real.log C' + ((r : ℝ) / 2) * (Real.log (n : ℝ) + Real.log (Real.log (n : ℝ))) := by
        have hpow_pos : (0 : ℝ) < ((n : ℝ) * Real.log n) ^ ((r : ℝ) / 2) :=
          Real.rpow_pos_of_pos (by linarith) _
        rw [Real.log_mul (ne_of_gt hC'_pos) (ne_of_gt hpow_pos),
          Real.log_rpow (by linarith),
          Real.log_mul (ne_of_gt hn_pos) (ne_of_gt hlog_pos)]
      rw [add_assoc, ← hlog_rhs]
      by_cases hq0 : #(denseGapTypes n r) = 0
      · rw [hq0, harmonic_zero]
        have hge1 : 1 ≤ C' * ((n : ℝ) * Real.log n) ^ ((r : ℝ) / 2) := by
          have hrpow1 : 1 ≤ ((n : ℝ) * Real.log n) ^ ((r : ℝ) / 2) :=
            Real.one_le_rpow h1_le_nlog (by positivity)
          nlinarith
        have hlog0 : 0 ≤ Real.log (C' * ((n : ℝ) * Real.log n) ^ ((r : ℝ) / 2)) :=
          Real.log_nonneg hge1
        simp
        linarith
      · have hq_pos : (0 : ℝ) < (#(denseGapTypes n r) : ℝ) :=
          Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq0)
        exact (harmonic_le_one_add_log _).trans
          (add_le_add le_rfl (Real.log_le_log hq_pos hd_le))
    have hsparse_le : (((n + 1).choose r : ℕ) : ℝ) / (n : ℝ) ^ (r + 2) ≤
        (2 : ℝ) ^ r / (n : ℝ) ^ 2 := by
      have hch_le : ((n + 1).choose r : ℕ) ≤ (n + 1) ^ r := by
        have h1 : (n + 1).choose r ≤ r.factorial * (n + 1).choose r :=
          Nat.le_mul_of_pos_left _ (Nat.factorial_pos r)
        rw [← Nat.descFactorial_eq_factorial_mul_choose] at h1
        exact h1.trans (Nat.descFactorial_le_pow (n + 1) r)
      have hn1_le : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
        exact_mod_cast (show n + 1 ≤ 2 * n by omega)
      have hnum : (((n + 1).choose r : ℕ) : ℝ) ≤ (2 * (n : ℝ)) ^ r := by
        have h1 : (((n + 1).choose r : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ r := by
          exact_mod_cast hch_le
        exact h1.trans (pow_le_pow_left₀ (by positivity) hn1_le r)
      calc
        (((n + 1).choose r : ℕ) : ℝ) / (n : ℝ) ^ (r + 2)
            ≤ (2 * (n : ℝ)) ^ r / (n : ℝ) ^ (r + 2) :=
              div_le_div_of_nonneg_right hnum (by positivity)
        _ = (2 : ℝ) ^ r / (n : ℝ) ^ 2 := by
              rw [mul_pow, pow_add]
              field_simp [ne_of_gt hn_pos]
    have hcoeff : (harmonic (#(denseGapTypes n r)) : ℝ) +
        (((n + 1).choose r : ℕ) : ℝ) / (n : ℝ) ^ (r + 2) ≤
        ((r : ℝ) / 2 + ε n) * Real.log n := by
      have heq : ((r : ℝ) / 2 + ε n) * Real.log n =
          ((r : ℝ) / 2) * Real.log n +
            (1 + Real.log C' + ((r : ℝ) / 2) * Real.log (Real.log (n : ℝ)) +
              (2 : ℝ) ^ r / (n : ℝ) ^ 2) := by
        dsimp only [ε]
        field_simp [ne_of_gt hlog_pos]
      rw [heq]
      linarith
    have hM_nonneg : (0 : ℝ) ≤ (layeredMax n r : ℝ) := Nat.cast_nonneg _
    calc
      (chainCoverNumber n r : ℝ)
          ≤ ((harmonic (#(denseGapTypes n r)) : ℝ) +
              (((n + 1).choose r : ℕ) : ℝ) / (n : ℝ) ^ (r + 2)) * (layeredMax n r : ℝ) := by
            linarith [hmain]
      _ ≤ ((r : ℝ) / 2 + ε n) * Real.log n * (layeredMax n r : ℝ) :=
            mul_le_mul_of_nonneg_right hcoeff hM_nonneg

/-- Eventually-bound form of **Theorem 1.4** (`\label{thm:fixed-r}`, `chain_covers.tex:158-164`):
for every fixed $r \ge 1$ and every $\varepsilon > 0$, for all sufficiently large $n$,
$N(n, r) \le \left(\frac{r}{2} + \varepsilon\right) \log n \cdot M(n, r)$. -/
theorem eventually_chainCoverNumber_le_fixed_length (r : ℕ) (hr : 1 ≤ r)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (chainCoverNumber n r : ℝ) ≤
        ((r : ℝ) / 2 + ε) * Real.log n * (layeredMax n r : ℝ) := by
  rcases chainCoverNumber_fixed_length_upper_bound r hr with ⟨δ, hδ_tendsto, hbound⟩
  have hδ_lt : ∀ᶠ n : ℕ in atTop, δ n < ε :=
    hδ_tendsto.eventually (gt_mem_nhds hε)
  filter_upwards [hδ_lt, eventually_ge_atTop (max r 2)] with n hδn hn
  have h1 := hbound n hn
  have hn2 : 2 ≤ n := le_trans (le_max_right r 2) hn
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hM_nonneg : (0 : ℝ) ≤ (layeredMax n r : ℝ) := Nat.cast_nonneg _
  have hstep : ((r : ℝ) / 2 + δ n) * Real.log n * (layeredMax n r : ℝ) ≤
      ((r : ℝ) / 2 + ε) * Real.log n * (layeredMax n r : ℝ) := by
    refine mul_le_mul_of_nonneg_right ?_ hM_nonneg
    exact mul_le_mul_of_nonneg_right (by linarith) hlog_nonneg
  exact h1.trans hstep

/-! ### 2.6 Balanced multinomial formula and small values cases -/

/-- Exact balanced multinomial formula for $M(n, r)$ for all $1 \le r \le n + 1$
(`chain_covers.tex:124, 443-465`): every maximizer in $\mathcal{A}_{n,r}$ has all $r + 1$ parts in
$\{q, q + 1\}$ where $q = \lfloor n / (r + 1) \rfloor$, with $n \bmod (r + 1)$ parts equal to
$q + 1$ and $r + 1 - (n \bmod (r + 1))$ parts equal to $q$. -/
theorem layeredMax_eq_balanced {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n + 1) :
    layeredMax n r =
      n.factorial /
        ((n / (r + 1) + 1).factorial ^ (n % (r + 1)) *
          (n / (r + 1)).factorial ^ (r + 1 - n % (r + 1))) := by
  set q := n / (r + 1)
  set rem := n % (r + 1)
  have hdiv_eq : (r + 1) * q + rem = n := by
    have h := Nat.div_add_mod n (r + 1)
    simpa [q, rem] using h
  have hrem_lt : rem < r + 1 := Nat.mod_lt n (Nat.succ_pos r)
  rcases exists_mem_admissibleGapVectors_eq_layeredMax hr1 hrn with ⟨m, hm_mem, hm_max⟩
  have hm : IsAdmissibleGapVector n r m := mem_admissibleGapVectors_iff.mp hm_mem
  have hbal : ∀ i j : Fin (r + 1), m i ≤ m j + 1 := by
    intro i j
    by_contra hlt
    have hdiff : m j + 2 * 1 ≤ m i := by omega
    set m' := Function.update (Function.update m i (m i - 1)) j (m j + 1)
    have hm' : IsAdmissibleGapVector n r m' := transfer_admissible hm le_rfl hdiff
    have hmul := multinomial_transfer_mul_eq hm le_rfl hdiff
    have hfac_lt : (m i - 1).factorial * (m j + 1).factorial <
        (m i).factorial * (m j).factorial := by
      have hmi : (m i).factorial = m i * (m i - 1).factorial := by
        have hpos : 1 ≤ m i := by omega
        simpa [Nat.sub_add_cancel hpos] using Nat.factorial_succ (m i - 1)
      have hmj : (m j + 1).factorial = (m j + 1) * (m j).factorial := Nat.factorial_succ (m j)
      rw [hmi, hmj]
      have hpos : 0 < (m i - 1).factorial * (m j).factorial := by positivity
      have hlt' : (m j + 1) * ((m i - 1).factorial * (m j).factorial) <
          m i * ((m i - 1).factorial * (m j).factorial) :=
        Nat.mul_lt_mul_of_pos_right (by omega) hpos
      linarith
    have hmax_le : Nat.multinomial univ m' ≤ Nat.multinomial univ m := by
      rw [hm_max]
      exact multinomial_le_layeredMax hm'
    have hpos_m : 0 < Nat.multinomial univ m := Nat.multinomial_pos univ m
    have hcontra : (m i - 1).factorial * (m j + 1).factorial * Nat.multinomial univ m' <
        (m i).factorial * (m j).factorial * Nat.multinomial univ m :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ hmax_le) (Nat.mul_lt_mul_of_pos_right hfac_lt hpos_m)
    exact lt_irrefl _ (hmul.symm ▸ hcontra)
  have hge_q : ∀ i : Fin (r + 1), q ≤ m i := by
    intro i
    by_contra hlt
    have hall : ∀ j : Fin (r + 1), m j ≤ q := fun j ↦ by
      have := hbal j i
      omega
    have hsum_lt : ∑ j : Fin (r + 1), m j < (r + 1) * q := by
      calc
        ∑ j : Fin (r + 1), m j
            = m i + ∑ j ∈ univ.erase i, m j := by
              rw [← sum_erase_add univ m (mem_univ i), add_comm]
        _ < q + ∑ _j ∈ univ.erase i, q := by
              refine Nat.add_lt_add_of_lt_of_le (by omega) ?_
              exact sum_le_sum fun j _ ↦ hall j
        _ = (r + 1) * q := by
              rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin,
                smul_eq_mul, Nat.add_sub_cancel]
              ring
    have hsum := hm.sum_eq
    omega
  have hle_q1 : ∀ i : Fin (r + 1), m i ≤ q + 1 := by
    intro i
    by_contra hlt
    have hall : ∀ j : Fin (r + 1), q + 1 ≤ m j := fun j ↦ by
      have := hbal i j
      omega
    have hsum_ge : (r + 1) * (q + 1) ≤ ∑ j : Fin (r + 1), m j := by
      calc
        (r + 1) * (q + 1) = ∑ _j : Fin (r + 1), (q + 1) := by
          rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
        _ ≤ ∑ j : Fin (r + 1), m j := sum_le_sum fun j _ ↦ hall j
    have hsum := hm.sum_eq
    nlinarith
  set S := univ.filter fun i : Fin (r + 1) ↦ m i = q + 1
  have hcardS : #S = rem := by
    have hsplit : ∑ i : Fin (r + 1), m i =
        (∑ i ∈ S, m i) + ∑ i ∈ Sᶜ, m i := (sum_add_sum_compl S m).symm
    have hS1 : ∑ i ∈ S, m i = #S * (q + 1) := by
      have hcongr : ∑ i ∈ S, m i = ∑ _i ∈ S, (q + 1) :=
        sum_congr rfl fun i hi ↦ (mem_filter.mp hi).2
      rw [hcongr, sum_const, smul_eq_mul]
    have hS0 : ∑ i ∈ Sᶜ, m i = (r + 1 - #S) * q := by
      have hcongr : ∑ i ∈ Sᶜ, m i = ∑ _i ∈ Sᶜ, q := by
        refine sum_congr rfl fun i hi ↦ ?_
        have hni : m i ≠ q + 1 := by
          intro heq
          exact (mem_compl.mp hi) (mem_filter.mpr ⟨mem_univ i, heq⟩)
        have h1 := hge_q i
        have h2 := hle_q1 i
        omega
      rw [hcongr, sum_const, card_compl, Fintype.card_fin, smul_eq_mul]
    have hSle : #S ≤ r + 1 := (card_le_univ S).trans (by simp)
    have hsum := hm.sum_eq
    rw [hsplit, hS1, hS0] at hsum
    have hcalc : #S * (q + 1) + (r + 1 - #S) * q = (r + 1) * q + #S := by
      have := Nat.sub_add_cancel hSle
      nlinarith
    omega
  have hprod : (∏ i : Fin (r + 1), (m i).factorial) =
      (q + 1).factorial ^ rem * q.factorial ^ (r + 1 - rem) := by
    have hsplit : (∏ i : Fin (r + 1), (m i).factorial) =
        (∏ i ∈ S, (m i).factorial) * ∏ i ∈ Sᶜ, (m i).factorial :=
      (prod_mul_prod_compl S (fun i ↦ (m i).factorial)).symm
    have hP1 : (∏ i ∈ S, (m i).factorial) = (q + 1).factorial ^ rem := by
      have hcongr : (∏ i ∈ S, (m i).factorial) = ∏ _i ∈ S, (q + 1).factorial :=
        prod_congr rfl fun i hi ↦ by rw [(mem_filter.mp hi).2]
      rw [hcongr, prod_const, hcardS]
    have hP0 : (∏ i ∈ Sᶜ, (m i).factorial) = q.factorial ^ (r + 1 - rem) := by
      have hcongr : (∏ i ∈ Sᶜ, (m i).factorial) = ∏ _i ∈ Sᶜ, q.factorial := by
        refine prod_congr rfl fun i hi ↦ ?_
        have hni : m i ≠ q + 1 := by
          intro heq
          exact (mem_compl.mp hi) (mem_filter.mpr ⟨mem_univ i, heq⟩)
        have h1 := hge_q i
        have h2 := hle_q1 i
        have hmq : m i = q := by omega
        rw [hmq]
      rw [hcongr, prod_const, card_compl, Fintype.card_fin, hcardS]
    rw [hsplit, hP1, hP0]
  have hspec : (∏ i : Fin (r + 1), (m i).factorial) * layeredMax n r = n.factorial := by
    rw [← hm_max, Nat.multinomial_spec, hm.sum_eq]
  rw [hprod] at hspec
  have hpos : 0 < (q + 1).factorial ^ rem * q.factorial ^ (r + 1 - rem) := by positivity
  rw [← hspec, Nat.mul_div_cancel_left _ hpos]

/-- Table value (`chain_covers.tex:454`): $M(1, 2) = 1$. -/
theorem layeredMax_1_2 : layeredMax 1 2 = 1 := by
  rw [layeredMax_eq_balanced (by omega) (by omega)]
  decide

/-- Table value (`chain_covers.tex:454`): $M(2, 2) = 2$. -/
theorem layeredMax_2_2 : layeredMax 2 2 = 2 := by
  rw [layeredMax_eq_balanced (by omega) (by omega)]
  decide

/-- Table value (`chain_covers.tex:454`): $M(3, 2) = 6$. -/
theorem layeredMax_3_2 : layeredMax 3 2 = 6 := by
  rw [layeredMax_eq_balanced (by omega) (by omega)]
  decide

/-- Table value (`chain_covers.tex:454`): $M(4, 2) = 12$. -/
theorem layeredMax_4_2 : layeredMax 4 2 = 12 := by
  rw [layeredMax_eq_balanced (by omega) (by omega)]
  decide

/-- Table value (`chain_covers.tex:445, 454`): $M(5, 2) = \binom{5}{1, 2, 2} = 30$. -/
theorem layeredMax_5_2 : layeredMax 5 2 = 30 := by
  rw [layeredMax_eq_balanced (by omega) (by omega)]
  decide

/-- Table value (`chain_covers.tex:454`): $M(6, 2) = 90$. -/
theorem layeredMax_6_2 : layeredMax 6 2 = 90 := by
  rw [layeredMax_eq_balanced (by omega) (by omega)]
  decide

/-- Table value (`chain_covers.tex:454`): $M(7, 2) = 210$. -/
theorem layeredMax_7_2 : layeredMax 7 2 = 210 := by
  rw [layeredMax_eq_balanced (by omega) (by omega)]
  decide

/-- Table value (`chain_covers.tex:454`): $M(8, 2) = 560$. -/
theorem layeredMax_8_2 : layeredMax 8 2 = 560 := by
  rw [layeredMax_eq_balanced (by omega) (by omega)]
  decide

/-- Table value (`chain_covers.tex:454`): $M(9, 2) = 1680$. -/
theorem layeredMax_9_2 : layeredMax 9 2 = 1680 := by
  rw [layeredMax_eq_balanced (by omega) (by omega)]
  decide

/-- Table value (`chain_covers.tex:462`): $M(6, 3) = \binom{6}{1, 1, 2, 2} = 180$. -/
theorem layeredMax_6_3 : layeredMax 6 3 = 180 := by
  rw [layeredMax_eq_balanced (by omega) (by omega)]
  decide

end Papers.arxiv_2606_29385

end
