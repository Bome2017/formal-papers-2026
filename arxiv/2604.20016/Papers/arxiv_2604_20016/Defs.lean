module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beibei Li, Wenge Guo, "Weighted Holm
   Procedures: Theory, Properties, and Recommendations", arXiv:2604.20016 (v1),
   https://arxiv.org/abs/2604.20016. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.MultipleTesting.EValue
public import Mathlib.Data.Fin.Tuple.Sort

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Section 2: Preliminaries and Two Weighted Holm Procedures

Formalizes Section 2 (`\label{prem}`) of Li and Guo, *Weighted Holm Procedures: Theory,
Properties, and Recommendations* (`arXiv:2604.20016v1`).

## Main declarations

- `weightedPValue`, `rawSort`, `weightedSort`, `orderedRawPValue`, `orderedRawWeight`,
  `orderedWeightedPValue`, `orderedWeightedWeight`, `tailWeightSum`.
- `whpCriticalValue`, `whpRejectSetWithPerm`, `whpRejectSet`, `whpRejectSetWithPerm_eq_of_monotone`,
  `whpRejectSetWithPerm_eq_whpRejectSet`.
- `wapCriticalValue`, `wapRejectSetWithPerm`, `wapRejectSet`,
  `whpRejectSetWithPerm_eq_wapRejectSetWithPerm`, `whpRejectSet_const_eq_wapRejectSet`.
- `whpRejectSet_eq_fixedSequence_of_monotone`, `strictMono_weightedPValue_of_weightRatio_lt`,
  `whpRejectSet_eq_fixedSequence_of_divergingWeights`, `rawSort_ne_weightedSort_of_diverging`,
  `divergingWeights_whpCriticalValue_bounds`.
- `fwerOnNulls`, `fwer_eq_fwerOnNulls_trueNulls`, `fwerOnNulls_eq_fwer`,
  `IsSuperUniform`, `IsSuperUniformIcc`, `IsSuperUniform.isSuperUniformIcc`.
- `minRankIn`, `minElemIn`, `upperRankSet` and rank-tail API.

## Source correspondence

From `WHP_R1.tex`:
- Section 2.1 (`\label{prem}`, lines 126–145): `weightedPValue`, `rawSort`, `weightedSort`,
  `orderedRawPValue`, `orderedWeightedPValue`, `tailWeightSum`, `Statistics.fwer`, `fwerOnNulls`,
  `fwer_eq_fwerOnNulls_trueNulls`, `IsSuperUniform`, `IsSuperUniformIcc`,
  `IsSuperUniform.isSuperUniformIcc`.
- Procedure 2.1 (`\label{whp}`, lines 151–157): `whpCriticalValue`, `whpRejectSetWithPerm`,
  `whpRejectSet`, `whpRejectSetWithPerm_eq_of_monotone`, `whpRejectSetWithPerm_eq_whpRejectSet`.
- Procedure 2.2 (`\label{wap}`, lines 159–165): `wapCriticalValue`, `wapRejectSetWithPerm`,
  `wapRejectSet`, `whpRejectSet_const_eq_wapRejectSet`.
- Remark 2.1 (`\label{divergingweights}`, lines 167–169):
  `whpRejectSet_eq_fixedSequence_of_monotone`, `strictMono_weightedPValue_of_weightRatio_lt`,
  `whpRejectSet_eq_fixedSequence_of_divergingWeights`, `rawSort_ne_weightedSort_of_diverging`,
  `divergingWeights_whpCriticalValue_bounds`.
- Section 10.1 (`\label{append}`, lines 712–735): `minRankIn`, `minElemIn`, `upperRankSet`,
  `subset_upperRankSet_minRankIn`, `sum_le_tailWeightSum_minRankIn`.
-/

public section

open MeasureTheory ProbabilityTheory Set PaperLib
open scoped Finset

namespace Papers.arxiv_2604_20016

variable {m : ℕ}

/-! ### Weighted $p$-Values and Orderings -/

/-- The weighted $p$-value $\tilde{P}_i = P_i / w_i$ for hypothesis $i \in \mathrm{Fin}\, m$. -/
noncomputable def weightedPValue (w p : Fin m → ℝ) (i : Fin m) : ℝ :=
  p i / w i

@[simp]
theorem weightedPValue_apply (w p : Fin m → ℝ) (i : Fin m) :
    weightedPValue w p i = p i / w i := by
  unfold weightedPValue; rfl

theorem weightedPValue_nonneg {w p : Fin m → ℝ} (hw : ∀ i, 0 < w i) (hp : ∀ i, 0 ≤ p i)
    (i : Fin m) : 0 ≤ weightedPValue w p i :=
  div_nonneg (hp i) (hw i).le

theorem weightedPValue_mono_right {w p q : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    (hpq : ∀ i, p i ≤ q i) (i : Fin m) :
    weightedPValue w p i ≤ weightedPValue w q i :=
  div_le_div_of_nonneg_right (hpq i) (hw i).le

theorem weightedPValue_le_iff {w p : Fin m → ℝ} (hw : ∀ i, 0 < w i) (i : Fin m) (c : ℝ) :
    weightedPValue w p i ≤ c ↔ p i ≤ w i * c := by
  rw [weightedPValue_apply, div_le_iff₀ (hw i), mul_comm]

/-- Canonical stable sorting permutation `(1), ..., (m)` for the raw $p$-values
$P_{(1)} \le \cdots \le P_{(m)}$, defined via `Tuple.sort p`. -/
noncomputable def rawSort (p : Fin m → ℝ) : Equiv.Perm (Fin m) :=
  Tuple.sort p

theorem rawSort_def (p : Fin m → ℝ) : rawSort p = Tuple.sort p := by
  unfold rawSort; rfl

/-- Canonical stable sorting permutation `(1)^*, ..., (m)^*` for the weighted $p$-values
$\tilde{P}_{(1)} \le \cdots \le \tilde{P}_{(m)}$, defined via `Tuple.sort (weightedPValue w p)`. -/
noncomputable def weightedSort (w p : Fin m → ℝ) : Equiv.Perm (Fin m) :=
  Tuple.sort (weightedPValue w p)

theorem weightedSort_def (w p : Fin m → ℝ) :
    weightedSort w p = Tuple.sort (weightedPValue w p) := by
  unfold weightedSort; rfl

theorem monotone_rawSort (p : Fin m → ℝ) : Monotone (p ∘ rawSort p) :=
  Tuple.monotone_sort p

theorem monotone_weightedSort (w p : Fin m → ℝ) :
    Monotone (weightedPValue w p ∘ weightedSort w p) :=
  Tuple.monotone_sort (weightedPValue w p)

/-- The $i$-th ordered raw $p$-value $P_{(i)}$. -/
noncomputable def orderedRawPValue (p : Fin m → ℝ) (i : Fin m) : ℝ :=
  p (rawSort p i)

@[simp]
theorem orderedRawPValue_apply (p : Fin m → ℝ) (i : Fin m) :
    orderedRawPValue p i = p (rawSort p i) := by
  unfold orderedRawPValue; rfl

/-- The weight $w_{(i)}$ associated with the $i$-th ordered raw $p$-value $P_{(i)}$. -/
noncomputable def orderedRawWeight (w p : Fin m → ℝ) (i : Fin m) : ℝ :=
  w (rawSort p i)

@[simp]
theorem orderedRawWeight_apply (w p : Fin m → ℝ) (i : Fin m) :
    orderedRawWeight w p i = w (rawSort p i) := by
  unfold orderedRawWeight; rfl

/-- The $i$-th ordered weighted $p$-value $\tilde{P}_{(i)}$. -/
noncomputable def orderedWeightedPValue (w p : Fin m → ℝ) (i : Fin m) : ℝ :=
  weightedPValue w p (weightedSort w p i)

@[simp]
theorem orderedWeightedPValue_apply (w p : Fin m → ℝ) (i : Fin m) :
    orderedWeightedPValue w p i = weightedPValue w p (weightedSort w p i) := by
  unfold orderedWeightedPValue; rfl

/-- The weight $w^*_{(i)}$ associated with the $i$-th ordered weighted $p$-value
$\tilde{P}_{(i)}$. -/
noncomputable def orderedWeightedWeight (w p : Fin m → ℝ) (i : Fin m) : ℝ :=
  w (weightedSort w p i)

@[simp]
theorem orderedWeightedWeight_apply (w p : Fin m → ℝ) (i : Fin m) :
    orderedWeightedWeight w p i = w (weightedSort w p i) := by
  unfold orderedWeightedWeight; rfl

theorem orderedRawPValue_mono (p : Fin m → ℝ) : Monotone (orderedRawPValue p) :=
  Tuple.monotone_sort p

theorem orderedWeightedPValue_mono (w p : Fin m → ℝ) :
    Monotone (orderedWeightedPValue w p) :=
  Tuple.monotone_sort (weightedPValue w p)

/-- If $p$ has distinct values, any permutation sorting $p$ in nondecreasing order equals
`rawSort p`. -/
theorem eq_rawSort_of_monotone_of_injective {p : Fin m → ℝ} {σ : Equiv.Perm (Fin m)}
    (hmono : Monotone (p ∘ σ)) (hinj : Function.Injective p) :
    σ = rawSort p := by
  rw [rawSort_def, Tuple.eq_sort_iff]
  refine ⟨hmono, ?_⟩
  rw [Tuple.isStable_iff]
  intro i j hij
  have : i = j := hinj hij
  subst this
  simp

/-- If the weighted $p$-values $\tilde{P}_i$ are distinct, any permutation sorting $\tilde{P}$ in
nondecreasing order equals `weightedSort w p`. -/
theorem eq_weightedSort_of_monotone_of_injective {w p : Fin m → ℝ} {σ : Equiv.Perm (Fin m)}
    (hmono : Monotone (weightedPValue w p ∘ σ))
    (hinj : Function.Injective (weightedPValue w p)) :
    σ = weightedSort w p :=
  eq_rawSort_of_monotone_of_injective hmono hinj

theorem eq_rawSort_of_strictMono {p : Fin m → ℝ} {σ : Equiv.Perm (Fin m)}
    (hstrict : StrictMono (p ∘ σ)) :
    σ = rawSort p := by
  refine eq_rawSort_of_monotone_of_injective hstrict.monotone ?_
  intro i j hij
  have hσ : (p ∘ σ) (σ.symm i) = (p ∘ σ) (σ.symm j) := by
    simp [Function.comp_apply, hij]
  exact σ.symm.injective (hstrict.injective hσ)

theorem eq_weightedSort_of_strictMono {w p : Fin m → ℝ} {σ : Equiv.Perm (Fin m)}
    (hstrict : StrictMono (weightedPValue w p ∘ σ)) :
    σ = weightedSort w p :=
  eq_rawSort_of_strictMono hstrict

/-! ### Tail Weight Sums Along an Ordering -/

/-- The tail weight sum $\sum_{k=j}^{m} w_{\sigma(k)}$ starting at rank $j \in \mathrm{Fin}\, m$
along an ordering permutation $\sigma$. -/
def tailWeightSum (w : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) (j : Fin m) : ℝ :=
  ∑ k ∈ Finset.Ici j, w (σ k)

@[simp]
theorem tailWeightSum_apply (w : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) (j : Fin m) :
    tailWeightSum w σ j = ∑ k ∈ Finset.Ici j, w (σ k) := by
  unfold tailWeightSum; rfl

theorem le_tailWeightSum_self {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i)
    (σ : Equiv.Perm (Fin m)) (j : Fin m) :
    w (σ j) ≤ tailWeightSum w σ j :=
  Finset.single_le_sum (fun k _ ↦ hw (σ k)) (Finset.mem_Ici.mpr le_rfl)

theorem tailWeightSum_pos {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    (σ : Equiv.Perm (Fin m)) (j : Fin m) :
    0 < tailWeightSum w σ j :=
  lt_of_lt_of_le (hw (σ j)) (le_tailWeightSum_self (fun i ↦ (hw i).le) σ j)

theorem tailWeightSum_antitone {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i)
    (σ : Equiv.Perm (Fin m)) : Antitone (tailWeightSum w σ) := by
  intro j₁ j₂ hj
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ici_subset_Ici.mpr hj)
    (fun k _ _ ↦ hw (σ k))

theorem tailWeightSum_strictAnti {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    (σ : Equiv.Perm (Fin m)) : StrictAnti (tailWeightSum w σ) := by
  intro j₁ j₂ hj
  have hsub : Finset.Ici j₂ ⊆ Finset.Ici j₁ := Finset.Ici_subset_Ici.mpr hj.le
  have hmem₁ : j₁ ∈ Finset.Ici j₁ := Finset.mem_Ici.mpr le_rfl
  have hnot₂ : j₁ ∉ Finset.Ici j₂ := by simp [hj]
  exact Finset.sum_lt_sum_of_subset hsub hmem₁ hnot₂ (hw (σ j₁)) (fun k _ _ ↦ (hw (σ k)).le)

theorem tailWeightSum_zero_eq_sum (w : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) (j : Fin m)
    (hj : ∀ k : Fin m, j ≤ k) :
    tailWeightSum w σ j = ∑ i : Fin m, w i := by
  have hIci : Finset.Ici j = Finset.univ := by
    ext k
    simp [hj k]
  rw [tailWeightSum_apply, hIci]
  exact Equiv.sum_comp σ w

theorem tailWeightSum_last {n : ℕ} (w : Fin (n + 1) → ℝ)
    (σ : Equiv.Perm (Fin (n + 1))) :
    tailWeightSum w σ (Fin.last n) = w (σ (Fin.last n)) := by
  have hIci : Finset.Ici (Fin.last n) = {Fin.last n} := by
    ext k
    simp only [Finset.mem_Ici, Finset.mem_singleton]
    exact ⟨fun hk ↦ le_antisymm (Fin.le_last k) hk, fun hk ↦ hk ▸ le_rfl⟩
  rw [tailWeightSum_apply, hIci, Finset.sum_singleton]

theorem tailWeightSum_castSucc {n : ℕ} (w : Fin (n + 1) → ℝ)
    (σ : Equiv.Perm (Fin (n + 1))) (j : Fin n) :
    tailWeightSum w σ (Fin.castSucc j) =
      w (σ (Fin.castSucc j)) + tailWeightSum w σ (Fin.succ j) := by
  have hIci : Finset.Ici (Fin.castSucc j) =
      insert (Fin.castSucc j) (Finset.Ici (Fin.succ j)) := by
    ext k
    simp only [Finset.mem_Ici, Finset.mem_insert]
    rw [Fin.le_iff_val_le_val, Fin.le_iff_val_le_val, Fin.ext_iff,
      Fin.val_castSucc, Fin.val_succ]
    omega
  have hnot : Fin.castSucc j ∉ Finset.Ici (Fin.succ j) := by
    simp only [Finset.mem_Ici, not_le]
    exact Fin.castSucc_lt_succ
  rw [tailWeightSum_apply, tailWeightSum_apply, hIci, Finset.sum_insert hnot]

/-! ### Two Weighted Holm Procedures (WHP and WAP) -/

/-- The WHP critical value $\alpha / \sum_{k=j}^{m} w_{\sigma(k)}$ at rank $j$ under ordering
permutation $\sigma$. -/
noncomputable def whpCriticalValue (w : Fin m → ℝ) (α : ℝ)
    (σ : Equiv.Perm (Fin m)) (j : Fin m) : ℝ :=
  α / tailWeightSum w σ j

@[simp]
theorem whpCriticalValue_apply (w : Fin m → ℝ) (α : ℝ)
    (σ : Equiv.Perm (Fin m)) (j : Fin m) :
    whpCriticalValue w α σ j = α / tailWeightSum w σ j := by
  unfold whpCriticalValue; rfl

theorem whpCriticalValue_mono {w : Fin m → ℝ} (hw : ∀ i, 0 < w i) {α : ℝ} (hα : 0 ≤ α)
    (σ : Equiv.Perm (Fin m)) : Monotone (whpCriticalValue w α σ) := by
  intro j₁ j₂ hj
  exact div_le_div_of_nonneg_left hα (tailWeightSum_pos hw σ j₂)
    (tailWeightSum_antitone (fun i ↦ (hw i).le) σ hj)

/-- Step-down weighted-$p$-value rejection set parameterized by an ordering permutation $\sigma$:
rejects $H_{\sigma(i)}$ iff $\tilde{P}_{\sigma(j)} \le \alpha / \sum_{k=j}^{m} w_{\sigma(k)}$
for all $j \le i$. -/
noncomputable def whpRejectSetWithPerm (w : Fin m → ℝ) (α : ℝ) (p : Fin m → ℝ)
    (σ : Equiv.Perm (Fin m)) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun h ↦
    ∀ j ≤ σ.symm h, weightedPValue w p (σ j) ≤ whpCriticalValue w α σ j

@[simp]
theorem mem_whpRejectSetWithPerm_iff (w : Fin m → ℝ) (α : ℝ) (p : Fin m → ℝ)
    (σ : Equiv.Perm (Fin m)) (h : Fin m) :
    h ∈ whpRejectSetWithPerm w α p σ ↔
      ∀ j ≤ σ.symm h, weightedPValue w p (σ j) ≤ whpCriticalValue w α σ j := by
  classical
  rw [whpRejectSetWithPerm, Finset.mem_filter]
  simp

/-- Holm's Weighted Holm Procedure (WHP), ordering hypotheses by their weighted $p$-values
$\tilde{P}_{(1)} \le \cdots \le \tilde{P}_{(m)}$. -/
noncomputable def whpRejectSet (w : Fin m → ℝ) (α : ℝ) (p : Fin m → ℝ) : Finset (Fin m) :=
  whpRejectSetWithPerm w α p (weightedSort w p)

theorem whpRejectSet_def (w : Fin m → ℝ) (α : ℝ) (p : Fin m → ℝ) :
    whpRejectSet w α p = whpRejectSetWithPerm w α p (weightedSort w p) := by
  unfold whpRejectSet; rfl

@[simp]
theorem mem_whpRejectSet_iff (w : Fin m → ℝ) (α : ℝ) (p : Fin m → ℝ) (h : Fin m) :
    h ∈ whpRejectSet w α p ↔
      ∀ j ≤ (weightedSort w p).symm h,
        weightedPValue w p (weightedSort w p j) ≤
          whpCriticalValue w α (weightedSort w p) j :=
  mem_whpRejectSetWithPerm_iff w α p (weightedSort w p) h

/-- Tie-invariance of WHP: for positive weights $w_i > 0$ and $\alpha \ge 0$, any two permutations
$\sigma_1, \sigma_2$ that sort $\tilde{P}$ in nondecreasing order yield the exact same WHP
rejection set. -/
theorem whpRejectSetWithPerm_eq_of_monotone {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    {α : ℝ} (hα : 0 ≤ α) (p : Fin m → ℝ)
    {σ₁ σ₂ : Equiv.Perm (Fin m)}
    (h₁ : Monotone (weightedPValue w p ∘ σ₁))
    (h₂ : Monotone (weightedPValue w p ∘ σ₂)) :
    whpRejectSetWithPerm w α p σ₁ = whpRejectSetWithPerm w α p σ₂ := by
  have hcomp : weightedPValue w p ∘ σ₁ = weightedPValue w p ∘ σ₂ :=
    Tuple.unique_monotone h₁ h₂
  have hval : ∀ k : Fin m, weightedPValue w p (σ₁ k) = weightedPValue w p (σ₂ k) :=
    congrFun hcomp
  suffices hsub : ∀ (τ₁ τ₂ : Equiv.Perm (Fin m)),
      Monotone (weightedPValue w p ∘ τ₁) →
      Monotone (weightedPValue w p ∘ τ₂) →
      (∀ k, weightedPValue w p (τ₁ k) = weightedPValue w p (τ₂ k)) →
      whpRejectSetWithPerm w α p τ₁ ⊆ whpRejectSetWithPerm w α p τ₂ from
    Finset.Subset.antisymm (hsub σ₁ σ₂ h₁ h₂ hval) (hsub σ₂ σ₁ h₂ h₁ fun k ↦ (hval k).symm)
  intro τ₁ τ₂ hτ₁ hτ₂ hτval h hh
  rw [mem_whpRejectSetWithPerm_iff] at hh ⊢
  intro j hj
  set c := weightedPValue w p (τ₂ j)
  have hc_le_h : c ≤ weightedPValue w p h := by
    have := hτ₂ hj
    simpa [Function.comp_apply, c] using this
  let S : Finset (Fin m) := Finset.univ.filter fun k : Fin m ↦ c ≤ weightedPValue w p (τ₁ k)
  have hSne : S.Nonempty :=
    ⟨τ₁.symm h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hc_le_h⟩⟩
  set j₀ := S.min' hSne
  have hj₀_mem : j₀ ∈ S := Finset.min'_mem S hSne
  have hc_le_j₀ : c ≤ weightedPValue w p (τ₁ j₀) := (Finset.mem_filter.mp hj₀_mem).2
  have hj₀_le_h : j₀ ≤ τ₁.symm h :=
    Finset.min'_le S (τ₁.symm h)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hc_le_h⟩)
  have hj₀_bound : weightedPValue w p (τ₁ j₀) ≤ whpCriticalValue w α τ₁ j₀ :=
    hh j₀ hj₀_le_h
  have hsum_le : tailWeightSum w τ₂ j ≤ tailWeightSum w τ₁ j₀ := by
    rw [tailWeightSum_apply, tailWeightSum_apply]
    rw [← Finset.sum_image (f := w) (g := τ₂) (fun x _ y _ hxy ↦ τ₂.injective hxy)]
    rw [← Finset.sum_image (f := w) (g := τ₁) (fun x _ y _ hxy ↦ τ₁.injective hxy)]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ ↦ (hw x).le)
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
    rw [Finset.mem_Ici] at hk
    have hck : c ≤ weightedPValue w p (τ₂ k) := hτ₂ hk
    have hck' : c ≤ weightedPValue w p (τ₁ (τ₁.symm (τ₂ k))) := by simpa using hck
    have hmin : j₀ ≤ τ₁.symm (τ₂ k) :=
      Finset.min'_le S (τ₁.symm (τ₂ k))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hck'⟩)
    exact Finset.mem_image.mpr ⟨τ₁.symm (τ₂ k), Finset.mem_Ici.mpr hmin, by simp⟩
  have hcrit_le : whpCriticalValue w α τ₁ j₀ ≤ whpCriticalValue w α τ₂ j :=
    div_le_div_of_nonneg_left hα (tailWeightSum_pos hw τ₂ j) hsum_le
  exact (hc_le_j₀.trans hj₀_bound).trans hcrit_le

/-- Any permutation $\sigma$ sorting $\tilde{P}$ in nondecreasing order produces the canonical
`whpRejectSet w α p`. -/
theorem whpRejectSetWithPerm_eq_whpRejectSet {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    {α : ℝ} (hα : 0 ≤ α) (p : Fin m → ℝ) {σ : Equiv.Perm (Fin m)}
    (hσ : Monotone (weightedPValue w p ∘ σ)) :
    whpRejectSetWithPerm w α p σ = whpRejectSet w α p :=
  whpRejectSetWithPerm_eq_of_monotone hw hα p hσ (monotone_weightedSort w p)

/-- The WAP critical value $\frac{w_{\sigma(j)}}{\sum_{k=j}^{m} w_{\sigma(k)}} \alpha$ at rank
$j$ under ordering permutation $\sigma$. -/
noncomputable def wapCriticalValue (w : Fin m → ℝ) (α : ℝ)
    (σ : Equiv.Perm (Fin m)) (j : Fin m) : ℝ :=
  (w (σ j) / tailWeightSum w σ j) * α

@[simp]
theorem wapCriticalValue_apply (w : Fin m → ℝ) (α : ℝ)
    (σ : Equiv.Perm (Fin m)) (j : Fin m) :
    wapCriticalValue w α σ j = (w (σ j) / tailWeightSum w σ j) * α := by
  unfold wapCriticalValue; rfl

/-- Step-down raw-$p$-value rejection set parameterized by an ordering permutation $\sigma$:
rejects $H_{\sigma(i)}$ iff $P_{\sigma(j)} \le \frac{w_{\sigma(j)}}{\sum_{k=j}^{m} w_{\sigma(k)}}
\alpha$ for all $j \le i$. -/
noncomputable def wapRejectSetWithPerm (w : Fin m → ℝ) (α : ℝ) (p : Fin m → ℝ)
    (σ : Equiv.Perm (Fin m)) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun h ↦
    ∀ j ≤ σ.symm h, p (σ j) ≤ wapCriticalValue w α σ j

@[simp]
theorem mem_wapRejectSetWithPerm_iff (w : Fin m → ℝ) (α : ℝ) (p : Fin m → ℝ)
    (σ : Equiv.Perm (Fin m)) (h : Fin m) :
    h ∈ wapRejectSetWithPerm w α p σ ↔
      ∀ j ≤ σ.symm h, p (σ j) ≤ wapCriticalValue w α σ j := by
  classical
  rw [wapRejectSetWithPerm, Finset.mem_filter]
  simp

/-- Benjamini and Hochberg's Weighted Alternative Holm Procedure (WAP), ordering hypotheses by
their raw $p$-values $P_{(1)} \le \cdots \le P_{(m)}$. -/
noncomputable def wapRejectSet (w : Fin m → ℝ) (α : ℝ) (p : Fin m → ℝ) : Finset (Fin m) :=
  wapRejectSetWithPerm w α p (rawSort p)

theorem wapRejectSet_def (w : Fin m → ℝ) (α : ℝ) (p : Fin m → ℝ) :
    wapRejectSet w α p = wapRejectSetWithPerm w α p (rawSort p) := by
  unfold wapRejectSet; rfl

@[simp]
theorem mem_wapRejectSet_iff (w : Fin m → ℝ) (α : ℝ) (p : Fin m → ℝ) (h : Fin m) :
    h ∈ wapRejectSet w α p ↔
      ∀ j ≤ (rawSort p).symm h, p (rawSort p j) ≤ wapCriticalValue w α (rawSort p) j :=
  mem_wapRejectSetWithPerm_iff w α p (rawSort p) h

/-- Equivalence of the WHP and WAP step-down inequality at rank $j$ under any common permutation
$\sigma$ when $w_i > 0$. -/
theorem weightedPValue_le_whpCriticalValue_iff {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    (α : ℝ) (p : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) (j : Fin m) :
    weightedPValue w p (σ j) ≤ whpCriticalValue w α σ j ↔
      p (σ j) ≤ wapCriticalValue w α σ j := by
  rw [weightedPValue_apply, whpCriticalValue_apply, wapCriticalValue_apply,
    div_le_iff₀ (hw (σ j)), div_mul_eq_mul_div, mul_comm α, div_mul_eq_mul_div]

/-- Under any common permutation $\sigma$, `whpRejectSetWithPerm` and `wapRejectSetWithPerm`
coincide whenever $w_i > 0$. -/
theorem whpRejectSetWithPerm_eq_wapRejectSetWithPerm {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    (α : ℝ) (p : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) :
    whpRejectSetWithPerm w α p σ = wapRejectSetWithPerm w α p σ := by
  ext h
  simp only [mem_whpRejectSetWithPerm_iff, mem_wapRejectSetWithPerm_iff]
  exact forall₂_congr fun j _ ↦ weightedPValue_le_whpCriticalValue_iff hw α p σ j

/-- When all weights are equal to a positive constant $c > 0$, WHP and WAP both reduce to the
unweighted Holm procedure and have identical rejection sets. -/
theorem whpRejectSet_const_eq_wapRejectSet {c : ℝ} (hc : 0 < c) (α : ℝ) (p : Fin m → ℝ) :
    whpRejectSet (fun _ : Fin m ↦ c) α p = wapRejectSet (fun _ : Fin m ↦ c) α p := by
  have hsort : rawSort p = weightedSort (fun _ : Fin m ↦ c) p := by
    rw [weightedSort_def, rawSort_def, Tuple.eq_sort_iff]
    refine ⟨?_, ?_⟩
    · intro i j hij
      exact div_le_div_of_nonneg_right (monotone_rawSort p hij) hc.le
    · rw [Tuple.isStable_iff]
      intro i j hij
      have hpij : p i = p j := by
        simp only [weightedPValue_apply] at hij
        exact (div_left_inj₀ hc.ne').mp hij
      exact (Tuple.isStable_iff p (Tuple.sort p)).mp (Tuple.isStable_sort p) hpij
  rw [whpRejectSet_def, wapRejectSet_def, ← hsort]
  exact whpRejectSetWithPerm_eq_wapRejectSetWithPerm (fun _ ↦ hc) α p (rawSort p)

/-! ### Fixed-Sequence Reduction and Diverging Weights -/

/-- When the weights preserve the fixed index order on weighted $p$-values
(`Monotone (weightedPValue w p)`), WHP coincides with fixed-sequence testing along the identity
permutation `Equiv.refl (Fin m)`. -/
theorem whpRejectSet_eq_fixedSequence_of_monotone {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    {α : ℝ} (hα : 0 ≤ α) (p : Fin m → ℝ)
    (hmono : Monotone (weightedPValue w p)) :
    whpRejectSet w α p =
      whpRejectSetWithPerm w α p (Equiv.refl (Fin m)) :=
  (whpRejectSetWithPerm_eq_whpRejectSet hw hα p (σ := Equiv.refl (Fin m)) hmono).symm

/-- If the weights drop rapidly enough relative to the $p$-values that
$p_k w_{k+1} < p_{k+1} w_k$ at every step, then the weighted $p$-values are strictly increasing and
`weightedSort w p = Equiv.refl _`. -/
theorem strictMono_weightedPValue_of_weightRatio_lt {n : ℕ} {w p : Fin (n + 1) → ℝ}
    (hw : ∀ i, 0 < w i)
    (hsep : ∀ k : Fin n, p (Fin.castSucc k) * w (Fin.succ k) <
      p (Fin.succ k) * w (Fin.castSucc k)) :
    StrictMono (weightedPValue w p) := by
  refine Fin.strictMono_iff_lt_succ.mpr fun k ↦ ?_
  rw [weightedPValue_apply, weightedPValue_apply, div_lt_div_iff₀ (hw _) (hw _)]
  exact hsep k

/-- Quantitative diverging-weights fixed-sequence reduction: if raw $p$-values satisfy
$c \le p_i \le 1$ and consecutive weights satisfy $w_{k+1} < c w_k$, then WHP strictly orders
hypotheses by index $1 < \cdots < m$ and reduces to fixed-sequence testing. -/
theorem whpRejectSet_eq_fixedSequence_of_divergingWeights {n : ℕ} {w p : Fin (n + 1) → ℝ}
    (hw : ∀ i, 0 < w i) {c : ℝ} (hp_low : ∀ i, c ≤ p i)
    (hp_high : ∀ i, p i ≤ 1)
    (hdiv : ∀ k : Fin n, w (Fin.succ k) < c * w (Fin.castSucc k))
    {α : ℝ} (hα : 0 ≤ α) :
    weightedSort w p = Equiv.refl (Fin (n + 1)) ∧
      whpRejectSet w α p = whpRejectSetWithPerm w α p (Equiv.refl (Fin (n + 1))) := by
  have hstrict : StrictMono (weightedPValue w p) := by
    refine strictMono_weightedPValue_of_weightRatio_lt hw fun k ↦ ?_
    calc
      p (Fin.castSucc k) * w (Fin.succ k)
        ≤ 1 * w (Fin.succ k) := mul_le_mul_of_nonneg_right (hp_high _) (hw _).le
      _ = w (Fin.succ k) := one_mul _
      _ < c * w (Fin.castSucc k) := hdiv k
      _ ≤ p (Fin.succ k) * w (Fin.castSucc k) :=
          mul_le_mul_of_nonneg_right (hp_low _) (hw _).le
  have hsort : weightedSort w p = Equiv.refl (Fin (n + 1)) := by
    symm
    exact eq_weightedSort_of_strictMono hstrict
  exact ⟨hsort, whpRejectSet_eq_fixedSequence_of_monotone hw hα p hstrict.monotone⟩

/-- Whenever $p_1 < p_0$ while weighted $p$-values are strictly increasing along `Fin (n + 2)`,
raw and weighted sorting permutations differ, decoupling WAP's raw ordering from WHP's fixed
sequence. -/
theorem rawSort_ne_weightedSort_of_diverging {n : ℕ} {w p : Fin (n + 2) → ℝ}
    (hp10 : p 1 < p 0) (hstrict : StrictMono (weightedPValue w p)) :
    rawSort p ≠ weightedSort w p := by
  have hws : weightedSort w p = Equiv.refl (Fin (n + 2)) := by
    symm
    exact eq_weightedSort_of_strictMono hstrict
  intro hEq
  have h01 : (0 : Fin (n + 2)) ≤ (1 : Fin (n + 2)) := by simp
  have hmono := monotone_rawSort p h01
  rw [Function.comp_apply, Function.comp_apply, hEq, hws] at hmono
  exact not_lt_of_ge hmono hp10

/-- Quantitative threshold convergence under geometric weight decay $w_{k+1} \le r w_k$
($r \ge 0$): at every step along the identity ordering, the raw-$p$-value threshold
$w_j \cdot \frac{\alpha}{\sum_{k \ge j} w_k}$ satisfies
$(1 - r)\alpha \le \text{threshold} \le \alpha$. -/
theorem divergingWeights_whpCriticalValue_bounds {n : ℕ} {w : Fin (n + 1) → ℝ}
    (hw : ∀ i, 0 < w i) {r : ℝ} (hr0 : 0 ≤ r)
    (hdecay : ∀ k : Fin n, w (Fin.succ k) ≤ r * w (Fin.castSucc k))
    {α : ℝ} (hα : 0 ≤ α) (j : Fin (n + 1)) :
    (1 - r) * α ≤ w j * whpCriticalValue w α (Equiv.refl (Fin (n + 1))) j ∧
      w j * whpCriticalValue w α (Equiv.refl (Fin (n + 1))) j ≤ α := by
  have hsum_pos : 0 < tailWeightSum w (Equiv.refl (Fin (n + 1))) j :=
    tailWeightSum_pos hw _ j
  have hw_le_sum : w j ≤ tailWeightSum w (Equiv.refl (Fin (n + 1))) j := by
    simpa using le_tailWeightSum_self (fun i ↦ (hw i).le) (Equiv.refl (Fin (n + 1))) j
  have hupper : w j * whpCriticalValue w α (Equiv.refl (Fin (n + 1))) j ≤ α := by
    rw [whpCriticalValue_apply, mul_div_left_comm]
    exact mul_le_of_le_one_right hα ((div_le_one hsum_pos).mpr hw_le_sum)
  have htail_le : (1 - r) * tailWeightSum w (Equiv.refl (Fin (n + 1))) j ≤ w j := by
    induction j using Fin.lastCases with
    | last =>
      rw [tailWeightSum_last, Equiv.refl_apply]
      nlinarith [hw (Fin.last n)]
    | cast j' =>
      have hsucc_sum : tailWeightSum w (Equiv.refl (Fin (n + 1))) (Fin.succ j') ≤
          r * tailWeightSum w (Equiv.refl (Fin (n + 1))) (Fin.castSucc j') := by
        have h1 : tailWeightSum w (Equiv.refl (Fin (n + 1))) (Fin.succ j') =
            ∑ k ∈ Finset.Ici j', w (Fin.succ k) := by
          rw [tailWeightSum_apply]
          refine (Finset.sum_bij (fun k _ ↦ Fin.succ k) ?_ ?_ ?_ ?_).symm
          · intro k hk
            rw [Finset.mem_Ici] at hk ⊢
            exact Fin.succ_le_succ_iff.mpr hk
          · intro _ _ _ _ hEq
            exact Fin.succ_inj.mp hEq
          · intro l hl
            rw [Finset.mem_Ici] at hl
            have h0 : 0 < (l : ℕ) := lt_of_lt_of_le (Fin.succ_pos j') hl
            refine ⟨l.pred (Fin.ne_of_gt (Fin.pos_of_ne_zero (by
              intro hzero
              have hval0 : (l : ℕ) = 0 := congrArg Fin.val hzero
              omega))), Finset.mem_Ici.mpr ?_, Fin.succ_pred _ _⟩
            rw [Fin.le_iff_val_le_val, Fin.val_pred]
            have : (Fin.succ j' : ℕ) ≤ (l : ℕ) := hl
            rw [Fin.val_succ] at this
            omega
          · intro _ _
            rfl
        have h2 : ∑ k ∈ Finset.Ici j', w (Fin.succ k) ≤
            r * ∑ k ∈ Finset.Ici j', w (Fin.castSucc k) := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun k _ ↦ hdecay k
        have h3 : ∑ k ∈ Finset.Ici j', w (Fin.castSucc k) ≤
            tailWeightSum w (Equiv.refl (Fin (n + 1))) (Fin.castSucc j') := by
          rw [tailWeightSum_apply, ← Finset.sum_image (f := fun x ↦ w x) (g := Fin.castSucc)
            (fun x _ y _ hxy ↦ Fin.castSucc_injective n hxy)]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ ↦ (hw x).le)
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
          exact Finset.mem_Ici.mpr (Fin.castSucc_le_castSucc_iff.mpr (Finset.mem_Ici.mp hk))
        exact h1 ▸ h2.trans (mul_le_mul_of_nonneg_left h3 hr0)
      rw [tailWeightSum_castSucc, Equiv.refl_apply] at hsucc_sum ⊢
      have hrS : r * (w j'.castSucc + tailWeightSum w (Equiv.refl (Fin (n + 1))) j'.succ) ≥
          tailWeightSum w (Equiv.refl (Fin (n + 1))) j'.succ := hsucc_sum
      nlinarith [hw j'.castSucc,
        tailWeightSum_pos hw (Equiv.refl (Fin (n + 1))) j'.succ]
  have hlower : (1 - r) * α ≤ w j * whpCriticalValue w α (Equiv.refl (Fin (n + 1))) j := by
    rw [whpCriticalValue_apply, mul_div_left_comm, mul_comm α]
    refine mul_le_mul_of_nonneg_right ?_ hα
    exact (le_div_iff₀ hsum_pos).mpr htail_le
  exact ⟨hlower, hupper⟩

/-! ### Familywise Error Rate (FWER) and Super-Uniformity -/

section StatisticalSetting

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- The familywise error rate $\mathrm{FWER} = \Pr(S \cap I_0 \ne \varnothing)$ with respect to
an explicit true-null index set $I_0 \subseteq \mathrm{Fin}\, m$. -/
noncomputable def fwerOnNulls (I₀ : Finset (Fin m)) (μ : Measure 𝒳)
    (S : 𝒳 → Finset (Fin m)) : ℝ :=
  μ.real {x | (S x ∩ I₀).Nonempty}

theorem fwerOnNulls_def (I₀ : Finset (Fin m)) (μ : Measure 𝒳)
    (S : 𝒳 → Finset (Fin m)) :
    fwerOnNulls I₀ μ S = μ.real {x | (S x ∩ I₀).Nonempty} := by
  unfold fwerOnNulls; rfl

/-- Canonical `Statistics.fwer H μ S` matches `fwerOnNulls (Statistics.trueNulls H μ) μ S`. -/
theorem fwer_eq_fwerOnNulls_trueNulls (H : Fin m → Set (Measure 𝒳)) (μ : Measure 𝒳)
    (S : 𝒳 → Finset (Fin m)) :
    Statistics.fwer H μ S = fwerOnNulls (Statistics.trueNulls H μ) μ S := by
  rw [Statistics.fwer_def, fwerOnNulls_def]

theorem fwerOnNulls_eq_fwer (H : Fin m → Set (Measure 𝒳)) (μ : Measure 𝒳)
    (S : 𝒳 → Finset (Fin m)) :
    fwerOnNulls (Statistics.trueNulls H μ) μ S = Statistics.fwer H μ S :=
  (fwer_eq_fwerOnNulls_trueNulls H μ S).symm

@[simp]
theorem fwerOnNulls_empty (μ : Measure 𝒳) (S : 𝒳 → Finset (Fin m)) :
    fwerOnNulls (∅ : Finset (Fin m)) μ S = 0 := by
  simp [fwerOnNulls_def]

theorem fwerOnNulls_mono {μ : Measure 𝒳} [IsFiniteMeasure μ] (I₀ : Finset (Fin m))
    {S₁ S₂ : 𝒳 → Finset (Fin m)} (hS : ∀ x, S₁ x ⊆ S₂ x) :
    fwerOnNulls I₀ μ S₁ ≤ fwerOnNulls I₀ μ S₂ := by
  refine measureReal_mono fun x hx ↦ ?_
  exact hx.mono (Finset.inter_subset_inter_right (hS x))

/-- Super-uniformity on $(0, 1)$: for each true null $i \in I_0$, $\Pr(P_i \le x) \le x$ for all
$x \in (0, 1)$. -/
def IsSuperUniform (I₀ : Finset (Fin m)) (μ : Measure 𝒳)
    (P : Fin m → 𝒳 → ℝ) : Prop :=
  ∀ i ∈ I₀, ∀ x ∈ Set.Ioo (0 : ℝ) 1, μ.real {ω | P i ω ≤ x} ≤ x

theorem isSuperUniform_iff (I₀ : Finset (Fin m)) (μ : Measure 𝒳) (P : Fin m → 𝒳 → ℝ) :
    IsSuperUniform I₀ μ P ↔
      ∀ i ∈ I₀, ∀ x ∈ Set.Ioo (0 : ℝ) 1, μ.real {ω | P i ω ≤ x} ≤ x :=
  Iff.rfl

/-- Super-uniformity on $[0, 1]$: for each true null $i \in I_0$, $\Pr(P_i \le x) \le x$ for all
$x \in [0, 1]$. -/
def IsSuperUniformIcc (I₀ : Finset (Fin m)) (μ : Measure 𝒳)
    (P : Fin m → 𝒳 → ℝ) : Prop :=
  ∀ i ∈ I₀, ∀ x ∈ Set.Icc (0 : ℝ) 1, μ.real {ω | P i ω ≤ x} ≤ x

theorem isSuperUniformIcc_iff (I₀ : Finset (Fin m)) (μ : Measure 𝒳) (P : Fin m → 𝒳 → ℝ) :
    IsSuperUniformIcc I₀ μ P ↔
      ∀ i ∈ I₀, ∀ x ∈ Set.Icc (0 : ℝ) 1, μ.real {ω | P i ω ≤ x} ≤ x :=
  Iff.rfl

theorem IsSuperUniformIcc.isSuperUniform {I₀ : Finset (Fin m)} {μ : Measure 𝒳}
    {P : Fin m → 𝒳 → ℝ} (h : IsSuperUniformIcc I₀ μ P) :
    IsSuperUniform I₀ μ P :=
  fun i hi x hx ↦ (isSuperUniformIcc_iff I₀ μ P).mp h i hi x ⟨hx.1.le, hx.2.le⟩

/-- Under a probability measure, super-uniformity on $(0, 1)$ automatically implies
super-uniformity on the closed interval $[0, 1]$. -/
theorem IsSuperUniform.isSuperUniformIcc {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {I₀ : Finset (Fin m)} {P : Fin m → 𝒳 → ℝ} (hP : IsSuperUniform I₀ μ P) :
    IsSuperUniformIcc I₀ μ P := by
  intro i hi x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · by_contra hpos
    push Not at hpos
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    have hmem : (1 / ((n : ℝ) + 1) : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
      refine ⟨by positivity, ?_⟩
      by_cases hn0 : n = 0
      · subst hn0
        exfalso
        have h1 : μ.real {ω | P i ω ≤ 0} ≤ 1 := measureReal_le_one
        norm_num at hn
        linarith
      · have hgt : (1 : ℝ) < (n : ℝ) + 1 := by
          have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn0)
          linarith
        exact (div_lt_one (by positivity)).mpr hgt
    have hsub : {ω | P i ω ≤ 0} ⊆ {ω | P i ω ≤ 1 / ((n : ℝ) + 1)} :=
      fun _ hω ↦ hω.trans hmem.1.le
    have hle : μ.real {ω | P i ω ≤ 0} ≤ 1 / ((n : ℝ) + 1) :=
      (measureReal_mono hsub).trans ((isSuperUniform_iff _ _ _).mp hP i hi _ hmem)
    linarith
  · by_cases hx1 : x < 1
    · exact (isSuperUniform_iff _ _ _).mp hP i hi x ⟨hx0, hx1⟩
    · push Not at hx1
      exact measureReal_le_one.trans hx1

/-- Under a probability measure and `IsSuperUniform I₀ μ P`, $\Pr(P_i \le x) \le x$ holds for
every $x \ge 0$. -/
theorem IsSuperUniform.prob_le_of_nonneg {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {I₀ : Finset (Fin m)} {P : Fin m → 𝒳 → ℝ} (hP : IsSuperUniform I₀ μ P)
    {i : Fin m} (hi : i ∈ I₀) {x : ℝ} (hx : 0 ≤ x) :
    μ.real {ω | P i ω ≤ x} ≤ x := by
  by_cases hx1 : x ≤ 1
  · exact (isSuperUniformIcc_iff _ _ _).mp hP.isSuperUniformIcc i hi x ⟨hx, hx1⟩
  · push Not at hx1
    exact measureReal_le_one.trans hx1.le

/-- Under a probability measure and `IsSuperUniform I₀ μ P`, $\Pr(P_i \le x) \le x$ holds for
every $x > 0$. -/
theorem IsSuperUniform.prob_le_of_pos {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {I₀ : Finset (Fin m)} {P : Fin m → 𝒳 → ℝ} (hP : IsSuperUniform I₀ μ P)
    {i : Fin m} (hi : i ∈ I₀) {x : ℝ} (hx : 0 < x) :
    μ.real {ω | P i ω ≤ x} ≤ x :=
  hP.prob_le_of_nonneg hi hx.le

end StatisticalSetting

/-! ### Minimum Rank in an Intersection Set and Upper Rank Sets -/

/-- The minimum rank $\min \{\sigma^{-1}(l) : l \in I\}$ of an element of $I$ along an ordering
permutation $\sigma$. -/
def minRankIn (σ : Equiv.Perm (Fin m)) (I : Finset (Fin m)) (hI : I.Nonempty) : Fin m :=
  (I.image σ.symm).min' (hI.image σ.symm)

theorem minRankIn_def (σ : Equiv.Perm (Fin m)) (I : Finset (Fin m)) (hI : I.Nonempty) :
    minRankIn σ I hI = (I.image σ.symm).min' (hI.image σ.symm) := by
  unfold minRankIn; rfl

/-- The element $\sigma(\mathrm{minRankIn}\,\sigma\,I\,hI) \in I$ achieving the minimum rank in
$I$ along $\sigma$. -/
def minElemIn (σ : Equiv.Perm (Fin m)) (I : Finset (Fin m)) (hI : I.Nonempty) : Fin m :=
  σ (minRankIn σ I hI)

theorem minElemIn_def (σ : Equiv.Perm (Fin m)) (I : Finset (Fin m)) (hI : I.Nonempty) :
    minElemIn σ I hI = σ (minRankIn σ I hI) := by
  unfold minElemIn; rfl

@[simp]
theorem symm_minElemIn (σ : Equiv.Perm (Fin m)) (I : Finset (Fin m)) (hI : I.Nonempty) :
    σ.symm (minElemIn σ I hI) = minRankIn σ I hI :=
  σ.symm_apply_apply _

theorem minRankIn_mem_image (σ : Equiv.Perm (Fin m)) (I : Finset (Fin m)) (hI : I.Nonempty) :
    minRankIn σ I hI ∈ I.image σ.symm :=
  Finset.min'_mem (I.image σ.symm) (hI.image σ.symm)

theorem minElemIn_mem (σ : Equiv.Perm (Fin m)) (I : Finset (Fin m)) (hI : I.Nonempty) :
    minElemIn σ I hI ∈ I := by
  rcases Finset.mem_image.mp (minRankIn_mem_image σ I hI) with ⟨l, hl, hsymm⟩
  rw [minElemIn_def, ← hsymm, σ.apply_symm_apply]
  exact hl

theorem minRankIn_le_symm (σ : Equiv.Perm (Fin m)) (I : Finset (Fin m)) (hI : I.Nonempty)
    {l : Fin m} (hl : l ∈ I) :
    minRankIn σ I hI ≤ σ.symm l :=
  Finset.min'_le (I.image σ.symm) (σ.symm l) (Finset.mem_image_of_mem σ.symm hl)

theorem minRankIn_le_of_apply_mem (σ : Equiv.Perm (Fin m)) (I : Finset (Fin m)) (hI : I.Nonempty)
    {k : Fin m} (hk : σ k ∈ I) :
    minRankIn σ I hI ≤ k := by
  simpa using minRankIn_le_symm σ I hI hk

theorem minRankIn_anti {σ : Equiv.Perm (Fin m)} {J I : Finset (Fin m)}
    (hJ : J.Nonempty) (hI : I.Nonempty) (hJI : J ⊆ I) :
    minRankIn σ I hI ≤ minRankIn σ J hJ :=
  minRankIn_le_of_apply_mem σ I hI (hJI (minElemIn_mem σ J hJ))

theorem minRankIn_eq_of_subset_of_minElemIn_mem {σ : Equiv.Perm (Fin m)} {J I : Finset (Fin m)}
    (hJ : J.Nonempty) (hI : I.Nonempty) (hJI : J ⊆ I) (hmem : minElemIn σ I hI ∈ J) :
    minRankIn σ J hJ = minRankIn σ I hI :=
  le_antisymm (minRankIn_le_of_apply_mem σ J hJ hmem) (minRankIn_anti hJ hI hJI)

theorem minElemIn_eq_of_subset_of_minElemIn_mem {σ : Equiv.Perm (Fin m)} {J I : Finset (Fin m)}
    (hJ : J.Nonempty) (hI : I.Nonempty) (hJI : J ⊆ I) (hmem : minElemIn σ I hI ∈ J) :
    minElemIn σ J hJ = minElemIn σ I hI :=
  congrArg σ (minRankIn_eq_of_subset_of_minElemIn_mem hJ hI hJI hmem)

theorem p_minElemIn_le {f : Fin m → ℝ} {σ : Equiv.Perm (Fin m)} (hmono : Monotone (f ∘ σ))
    (I : Finset (Fin m)) (hI : I.Nonempty) {l : Fin m} (hl : l ∈ I) :
    f (minElemIn σ I hI) ≤ f l := by
  have hle := hmono (minRankIn_le_symm σ I hI hl)
  simpa [minElemIn_def] using hle

theorem p_minElemIn_rawSort_le (p : Fin m → ℝ) (I : Finset (Fin m)) (hI : I.Nonempty)
    {l : Fin m} (hl : l ∈ I) :
    p (minElemIn (rawSort p) I hI) ≤ p l :=
  p_minElemIn_le (monotone_rawSort p) I hI hl

theorem weightedPValue_minElemIn_weightedSort_le (w p : Fin m → ℝ) (I : Finset (Fin m))
    (hI : I.Nonempty) {l : Fin m} (hl : l ∈ I) :
    weightedPValue w p (minElemIn (weightedSort w p) I hI) ≤ weightedPValue w p l :=
  p_minElemIn_le (monotone_weightedSort w p) I hI hl

/-- The upper rank tail index set $I_{(i)}^+ = \{\sigma(k) : i \le k\}$. -/
def upperRankSet (σ : Equiv.Perm (Fin m)) (i : Fin m) : Finset (Fin m) :=
  (Finset.Ici i).image σ

theorem upperRankSet_def (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    upperRankSet σ i = (Finset.Ici i).image σ := by
  unfold upperRankSet; rfl

@[simp]
theorem mem_upperRankSet_iff (σ : Equiv.Perm (Fin m)) (i l : Fin m) :
    l ∈ upperRankSet σ i ↔ i ≤ σ.symm l := by
  rw [upperRankSet, Finset.mem_image]
  constructor
  · rintro ⟨k, hk, rfl⟩
    simpa using Finset.mem_Ici.mp hk
  · intro h
    exact ⟨σ.symm l, Finset.mem_Ici.mpr h, σ.apply_symm_apply l⟩

theorem apply_mem_upperRankSet_iff (σ : Equiv.Perm (Fin m)) (i k : Fin m) :
    σ k ∈ upperRankSet σ i ↔ i ≤ k := by
  simp

theorem self_mem_upperRankSet (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    σ i ∈ upperRankSet σ i := by
  simp

theorem upperRankSet_nonempty (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    (upperRankSet σ i).Nonempty :=
  ⟨σ i, self_mem_upperRankSet σ i⟩

@[simp]
theorem minRankIn_upperRankSet (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    minRankIn σ (upperRankSet σ i) (upperRankSet_nonempty σ i) = i := by
  refine le_antisymm (minRankIn_le_of_apply_mem σ _ _ (self_mem_upperRankSet σ i)) ?_
  have hmem := minElemIn_mem σ (upperRankSet σ i) (upperRankSet_nonempty σ i)
  rwa [minElemIn_def, apply_mem_upperRankSet_iff] at hmem

@[simp]
theorem minElemIn_upperRankSet (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    minElemIn σ (upperRankSet σ i) (upperRankSet_nonempty σ i) = σ i := by
  simp [minElemIn_def]

theorem sum_upperRankSet_eq_tailWeightSum (w : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    ∑ l ∈ upperRankSet σ i, w l = tailWeightSum w σ i := by
  rw [upperRankSet, tailWeightSum_apply,
    Finset.sum_image (fun x _ y _ hxy ↦ σ.injective hxy)]

/-- Any nonempty set $I$ whose minimum rank along $\sigma$ is $i$ satisfies
$I \subseteq \mathrm{upperRankSet}\,\sigma\,i$. -/
theorem subset_upperRankSet_minRankIn (σ : Equiv.Perm (Fin m)) (I : Finset (Fin m))
    (hI : I.Nonempty) :
    I ⊆ upperRankSet σ (minRankIn σ I hI) := by
  intro l hl
  rw [mem_upperRankSet_iff]
  exact minRankIn_le_symm σ I hI hl

/-- Weight sum comparison $\sum_{l \in I} w_l \le \sum_{k=i}^{m} w_{\sigma(k)}$ when
$i = \mathrm{minRankIn}\,\sigma\,I\,hI$ and weights are nonnegative. -/
theorem sum_le_tailWeightSum_minRankIn {w : Fin m → ℝ} (hw : ∀ l, 0 ≤ w l)
    (σ : Equiv.Perm (Fin m)) (I : Finset (Fin m)) (hI : I.Nonempty) :
    ∑ l ∈ I, w l ≤ tailWeightSum w σ (minRankIn σ I hI) := by
  rw [← sum_upperRankSet_eq_tailWeightSum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (subset_upperRankSet_minRankIn σ I hI)
    (fun l _ _ ↦ hw l)

end Papers.arxiv_2604_20016
