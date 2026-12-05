module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabel Fernandez Abad, Sophie Klumper,
   Guido Schäfer, "Beyond Stability: Improved Efficiency Guarantees for $α$-Stable Matchings",
   arXiv:2607.17949, https://arxiv.org/abs/2607.17949. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_17949.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stability--Efficiency Tradeoff for $\alpha$-Stable Matchings

Formalization of Section 3 (Propositions 1 and 2, `prop:bounds1` and `prop:bounds2`) and the
tightness example from Figure 1 (`fig:SQM_mu`) of *Beyond Stability: Improved Efficiency Guarantees
for $\alpha$-Stable Matchings* (`arXiv:2607.17949`, `main.tex:133-168, 365-427`).

## Main definitions

* `PreferenceGraph.replaceEdge`: swaps a blocking pair `(i₀, j₀)` into a matching `M`, removing
  any existing edges incident to `i₀` or `j₀`.
* `tradeoffExample`: the 2-by-2 $\mu$-bounded preference graph of Figure 1 (`fig:SQM_mu`).

## Main results

* `PreferenceGraph.isAlphaStable_of_isOptimalMatching`: for $\alpha \le \mu / (\mu + 1)$,
  every optimal matching of a $\mu$-bounded preference graph is $\alpha$-stable
  (Proposition 1(a), `prop:bounds1`).
* `PreferenceGraph.exists_oneEfficient_isAlphaStable`: existence of a $1$-efficient
  $\alpha$-stable matching when $\alpha \le \mu / (\mu + 1)$ (Proposition 1(a)).
* `not_exists_efficient_alphaStable_above_bound`: for $\alpha \in (\mu / (\mu + 1), 1]$ and
  $\delta > 0$, there exists a nonempty $\mu$-bounded preference graph with no
  $(\frac{1}{\alpha}\cdot\frac{\mu}{\mu+1} + \delta)$-efficient $\alpha$-stable matching
  (Proposition 1(b), `prop:bounds1`).
* `PreferenceGraph.isAtLeastGammaEfficient_of_isAlphaStable`: every $\alpha$-stable matching of a
  $\mu$-bounded preference graph is at least $(\alpha \cdot \frac{\mu}{\mu+1})$-efficient
  (Proposition 2, `prop:bounds2`).
-/

public section

namespace Papers.arxiv_2607_17949

open Finset

namespace PreferenceGraph

variable {L R : Type*}

/-- Swap the edge `(i₀, j₀)` into matching `M`, removing any existing edges incident to `i₀` or
`j₀` (`main.tex:393`). -/
def replaceEdge [DecidableEq L] [DecidableEq R] (M : L ≃. R) (i₀ : L) (j₀ : R) : L ≃. R where
  toFun i :=
    if i = i₀ then some j₀
    else if M i = some j₀ then none
    else M i
  invFun j :=
    if j = j₀ then some i₀
    else if M.symm j = some i₀ then none
    else M.symm j
  inv i j := by
    by_cases hj : j = j₀
    · subst hj
      simp only [↓reduceIte, Option.some.injEq]
      by_cases hi : i = i₀
      · subst hi
        simp
      · simp only [hi, ↓reduceIte]
        constructor
        · intro h
          exact absurd h.symm hi
        · intro h
          by_cases hmi : M i = some j
          · simp [hmi] at h
          · simp [hmi] at h
    · simp only [hj, ↓reduceIte]
      by_cases hsym : M.symm j = some i₀
      · simp only [hsym, ↓reduceIte, reduceCtorEq, false_iff]
        have hmi₀ : M i₀ = some j := M.eq_some_iff.mp hsym
        by_cases hi : i = i₀
        · subst hi
          simp [Ne.symm hj]
        · simp only [hi, ↓reduceIte]
          by_cases hmi : M i = some j₀
          · simp [hmi]
          · simp only [hmi, ↓reduceIte]
            intro hEq
            exact hi (M.inj hEq hmi₀)
      · simp only [hsym, ↓reduceIte]
        constructor
        · intro h
          have hmi : M i = some j := M.eq_some_iff.mp h
          have hi : i ≠ i₀ := by
            rintro rfl
            exact hsym h
          simp [hi, hmi, hj]
        · intro h
          by_cases hi : i = i₀
          · subst hi
            simp only [↓reduceIte, Option.some.injEq] at h
            exact absurd h.symm hj
          · simp only [hi, ↓reduceIte] at h
            by_cases hmi : M i = some j₀
            · simp [hmi] at h
            · simp only [hmi, ↓reduceIte] at h
              exact M.eq_some_iff.mpr h

/-- Replacing a compatible edge preserves the matching property. -/
theorem isMatching_replaceEdge [DecidableEq L] [DecidableEq R] {G : PreferenceGraph L R}
    {M : L ≃. R} (hM : G.IsMatching M) {i₀ : L} {j₀ : R} (hcomp : G.IsCompatible i₀ j₀) :
    G.IsMatching (replaceEdge M i₀ j₀) := by
  rw [G.isMatching_iff] at hM ⊢
  intro i j hij
  change (if i = i₀ then some j₀ else if M i = some j₀ then none else M i) = some j at hij
  by_cases hi : i = i₀
  · subst hi
    simp only [↓reduceIte, Option.some.injEq] at hij
    subst hij
    exact hcomp
  · simp only [hi, ↓reduceIte] at hij
    by_cases hmi : M i = some j₀
    · simp [hmi] at hij
    · simp only [hmi, ↓reduceIte] at hij
      exact hM i j hij

/-- Weight of the edge incident to left agent `i` in `M` (or `0` if lonely). -/
private def leftEdgeWeight (G : PreferenceGraph L R) (M : L ≃. R) (i : L) : ℝ :=
  match M i with
  | some j => G.v i j + G.w j i
  | none => 0

/-- Weight of the edge incident to right agent `j` in `M` (or `0` if lonely). -/
private def rightEdgeWeight (G : PreferenceGraph L R) (M : L ≃. R) (j : R) : ℝ :=
  match M.symm j with
  | some i => G.v i j + G.w j i
  | none => 0

private theorem socialWelfare_replaceEdge [Fintype L] [DecidableEq L] [DecidableEq R]
    (G : PreferenceGraph L R) (M : L ≃. R) {i₀ : L} {j₀ : R} (hnot : M i₀ ≠ some j₀) :
    G.socialWelfare (replaceEdge M i₀ j₀) + leftEdgeWeight G M i₀ + rightEdgeWeight G M j₀ =
      G.socialWelfare M + (G.v i₀ j₀ + G.w j₀ i₀) := by
  have hsum_new : G.socialWelfare (replaceEdge M i₀ j₀) =
      ∑ i : L, if i = i₀ then G.v i₀ j₀ + G.w j₀ i₀
        else if M i = some j₀ then 0
        else leftEdgeWeight G M i := by
    rw [G.socialWelfare_eq_sum_left]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (match (if i = i₀ then some j₀ else if M i = some j₀ then none else M i) with
      | some j => G.v i j + G.w j i | none => 0) = _
    by_cases hi : i = i₀
    · subst hi; simp only [↓reduceIte]
    · simp only [hi, ↓reduceIte]
      by_cases hmi : M i = some j₀
      · simp only [hmi, ↓reduceIte]
      · simp only [hmi, ↓reduceIte, leftEdgeWeight]
  have hsum_old : G.socialWelfare M = ∑ i : L, leftEdgeWeight G M i := by
    rw [G.socialWelfare_eq_sum_left]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases h : M i <;> simp [leftEdgeWeight, h]
  rw [hsum_new, hsum_old]
  cases hsym : M.symm j₀ with
  | none =>
    have hno : ∀ i : L, M i ≠ some j₀ := fun i h => by
      have := M.eq_some_iff.mpr h
      rw [hsym] at this
      cases this
    have hsum :
        (∑ i : L, if i = i₀ then G.v i₀ j₀ + G.w j₀ i₀
          else if M i = some j₀ then 0
          else leftEdgeWeight G M i) + leftEdgeWeight G M i₀ =
        (∑ i : L, leftEdgeWeight G M i) + (G.v i₀ j₀ + G.w j₀ i₀) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have herase :
          ∑ i ∈ Finset.univ.erase i₀,
            (if i = i₀ then G.v i₀ j₀ + G.w j₀ i₀
              else if M i = some j₀ then 0
              else leftEdgeWeight G M i) =
          ∑ i ∈ Finset.univ.erase i₀, leftEdgeWeight G M i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
        simp [hne, hno i]
      rw [herase]
      simp only [↓reduceIte]
      ring
    simp only [rightEdgeWeight, hsym, add_zero]
    exact hsum
  | some i₁ =>
    have hi₁ : M i₁ = some j₀ := M.eq_some_iff.mp hsym
    have hne₁₀ : i₁ ≠ i₀ := by
      rintro rfl
      exact hnot hi₁
    have huniq : ∀ i : L, M i = some j₀ ↔ i = i₁ := fun i =>
      ⟨fun h => M.inj h hi₁, fun h => h ▸ hi₁⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hmem₁ : i₁ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hne₁₀, Finset.mem_univ i₁⟩
    rw [← Finset.add_sum_erase _ _ hmem₁, ← Finset.add_sum_erase _ _ hmem₁]
    have herase :
        ∑ i ∈ (Finset.univ.erase i₀).erase i₁,
          (if i = i₀ then G.v i₀ j₀ + G.w j₀ i₀
            else if M i = some j₀ then 0
            else leftEdgeWeight G M i) =
        ∑ i ∈ (Finset.univ.erase i₀).erase i₁, leftEdgeWeight G M i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi1 : i ≠ i₁ := (Finset.mem_erase.mp hi).1
      have hi0 : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      have hmi : M i ≠ some j₀ := fun h => hi1 ((huniq i).mp h)
      simp [hi0, hmi]
    rw [herase]
    simp only [↓reduceIte, hne₁₀, hi₁, leftEdgeWeight, rightEdgeWeight, hsym]
    ring

/-- **Proposition 1(a) (`prop:bounds1`, `main.tex:371-395`)**: if `G` has $\mu$-bounded valuations
and $\alpha \le \mu / (\mu + 1)$, then every social-welfare optimal matching `Mopt` is
$\alpha$-stable. -/
theorem isAlphaStable_of_isOptimalMatching [Fintype L] {G : PreferenceGraph L R} {μ α : ℝ}
    (hμ : 0 < μ) (hb : G.IsMuBounded μ) (hα : α ≤ μ / (μ + 1))
    {Mopt : L ≃. R} (hopt : G.IsOptimalMatching Mopt) : G.IsAlphaStable α Mopt := by
  classical
  rw [G.isOptimalMatching_iff] at hopt
  rw [G.isAlphaStable_iff]
  refine ⟨hopt.1, fun i j hblk => ?_⟩
  rw [G.isAlphaBlocking_iff] at hblk
  obtain ⟨hcomp, hv, hw⟩ := hblk
  have hμ1 : 0 < μ + 1 := by linarith
  have hα_le_one : α ≤ 1 := by
    have : μ / (μ + 1) ≤ 1 := (div_le_one hμ1).mpr (by linarith)
    linarith
  have hnot : Mopt i ≠ some j := fun hij =>
    G.not_isAlphaBlocking_of_mem hα_le_one hij ((G.isAlphaBlocking_iff).mpr ⟨hcomp, hv, hw⟩)
  have hfac : α * ((μ + 1) / μ) ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_right hα (div_nonneg hμ1.le hμ.le)
    have heq : μ / (μ + 1) * ((μ + 1) / μ) = 1 := by field_simp [hμ.ne', hμ1.ne']
    linarith
  have hleft : leftEdgeWeight G Mopt i < G.v i j := by
    have hle : leftEdgeWeight G Mopt i ≤ (μ + 1) / μ * G.leftVal Mopt i := by
      unfold leftEdgeWeight
      cases hmi : Mopt i with
      | none => rw [G.leftVal_of_eq_none hmi, mul_zero]
      | some j' =>
        rw [G.leftVal_of_eq_some hmi]
        exact hb.sum_le_mul_v hμ ((G.isMatching_iff.mp hopt.1) i j' hmi)
    have hlt : (μ + 1) / μ * G.leftVal Mopt i < (μ + 1) / μ * (α * G.v i j) :=
      mul_lt_mul_of_pos_left hv (div_pos hμ1 hμ)
    have hle2 : (μ + 1) / μ * (α * G.v i j) ≤ G.v i j := by
      calc
        (μ + 1) / μ * (α * G.v i j) = (α * ((μ + 1) / μ)) * G.v i j := by ring
        _ ≤ 1 * G.v i j := mul_le_mul_of_nonneg_right hfac (G.v_nonneg i j)
        _ = G.v i j := one_mul _
    linarith
  have hright : rightEdgeWeight G Mopt j < G.w j i := by
    have hle : rightEdgeWeight G Mopt j ≤ (μ + 1) / μ * G.rightVal Mopt j := by
      unfold rightEdgeWeight
      cases hmj : Mopt.symm j with
      | none => rw [G.rightVal_of_eq_none hmj, mul_zero]
      | some i' =>
        rw [G.rightVal_of_eq_some hmj]
        exact hb.sum_le_mul_w hμ ((G.isMatching_iff.mp hopt.1) i' j (Mopt.eq_some_iff.mp hmj))
    have hlt : (μ + 1) / μ * G.rightVal Mopt j < (μ + 1) / μ * (α * G.w j i) :=
      mul_lt_mul_of_pos_left hw (div_pos hμ1 hμ)
    have hle2 : (μ + 1) / μ * (α * G.w j i) ≤ G.w j i := by
      calc
        (μ + 1) / μ * (α * G.w j i) = (α * ((μ + 1) / μ)) * G.w j i := by ring
        _ ≤ 1 * G.w j i := mul_le_mul_of_nonneg_right hfac (G.w_nonneg j i)
        _ = G.w j i := one_mul _
    linarith
  have hswap := socialWelfare_replaceEdge G Mopt hnot
  have hgt : G.socialWelfare Mopt < G.socialWelfare (replaceEdge Mopt i j) := by linarith
  have hle_opt : G.socialWelfare (replaceEdge Mopt i j) ≤ G.socialWelfare Mopt :=
    hopt.2 _ (isMatching_replaceEdge hopt.1 hcomp)
  linarith

/-- **Proposition 1(a) (`prop:bounds1`, `main.tex:374`)**: if `G` has $\mu$-bounded valuations
and $\alpha \le \mu / (\mu + 1)$, then there exists a $1$-efficient $\alpha$-stable matching. -/
theorem exists_oneEfficient_isAlphaStable [Fintype L] [Finite R] {G : PreferenceGraph L R}
    {μ α : ℝ} (hμ : 0 < μ) (hb : G.IsMuBounded μ) (hα : α ≤ μ / (μ + 1)) :
    ∃ M : L ≃. R, G.IsAlphaStable α M ∧ G.IsGammaEfficient 1 M := by
  obtain ⟨Mopt, hopt⟩ := G.exists_isOptimalMatching
  exact ⟨Mopt, isAlphaStable_of_isOptimalMatching hμ hb hα hopt,
    hopt.isGammaEfficient_one⟩

/-- **Proposition 2 (`prop:bounds2`, `main.tex:404-423`)**: for any $\mu$-bounded preference graph
`G` and $\alpha > 0$, every $\alpha$-stable matching `M` is at least
$(\alpha \cdot \frac{\mu}{\mu+1})$-efficient. -/
theorem isAtLeastGammaEfficient_of_isAlphaStable [Fintype L] [Finite R]
    {G : PreferenceGraph L R} {μ α : ℝ} (hμ : 0 < μ) (hb : G.IsMuBounded μ)
    (hα : 0 < α) {M : L ≃. R} (hM : G.IsAlphaStable α M) :
    G.IsAtLeastGammaEfficient (α * (μ / (μ + 1))) M := by
  classical
  let _ : Fintype R := Fintype.ofFinite R
  rw [G.isAlphaStable_iff] at hM
  rw [G.isAtLeastGammaEfficient_iff]
  refine ⟨hM.1, fun Mopt hopt => ?_⟩
  rw [G.isOptimalMatching_iff] at hopt
  have hμ1 : 0 < μ + 1 := by linarith
  -- Split the edges of Mopt into E₁ (covered by i's valuation) and E₂ (covered by j's valuation)
  let E₁ : Finset (L × R) := (edgeFinset Mopt).filter fun e => α * G.v e.1 e.2 ≤ G.leftVal M e.1
  let E₂ : Finset (L × R) := (edgeFinset Mopt).filter fun e => α * G.w e.2 e.1 ≤ G.rightVal M e.2
  have hcover : edgeFinset Mopt ⊆ E₁ ∪ E₂ := by
    intro e he
    rw [mem_edgeFinset] at he
    have hcomp : G.IsCompatible e.1 e.2 := (G.isMatching_iff.mp hopt.1) e.1 e.2 he
    have hnb : ¬ (G.leftVal M e.1 < α * G.v e.1 e.2 ∧ G.rightVal M e.2 < α * G.w e.2 e.1) :=
      fun h => hM.2 e.1 e.2 (G.isAlphaBlocking_iff.mpr ⟨hcomp, h.1, h.2⟩)
    rw [Finset.mem_union]
    by_cases hv : α * G.v e.1 e.2 ≤ G.leftVal M e.1
    · exact Or.inl (Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr he, hv⟩)
    · push Not at hv
      have hw : α * G.w e.2 e.1 ≤ G.rightVal M e.2 := by
        by_contra hlt
        push Not at hlt
        exact hnb ⟨hv, hlt⟩
      exact Or.inr (Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr he, hw⟩)
  have hsplit : G.socialWelfare Mopt ≤
      (∑ e ∈ E₁, (G.v e.1 e.2 + G.w e.2 e.1)) + (∑ e ∈ E₂, (G.v e.1 e.2 + G.w e.2 e.1)) := by
    rw [G.socialWelfare_eq_sum_edgeFinset Mopt]
    have hsub : ∑ e ∈ edgeFinset Mopt, (G.v e.1 e.2 + G.w e.2 e.1) ≤
        ∑ e ∈ E₁ ∪ E₂, (G.v e.1 e.2 + G.w e.2 e.1) :=
      Finset.sum_le_sum_of_subset_of_nonneg hcover fun e _ _ =>
        add_nonneg (G.v_nonneg e.1 e.2) (G.w_nonneg e.2 e.1)
    have hunion := Finset.sum_union_inter (s₁ := E₁) (s₂ := E₂)
      (f := fun e : L × R => G.v e.1 e.2 + G.w e.2 e.1)
    have hinter : 0 ≤ ∑ e ∈ E₁ ∩ E₂, (G.v e.1 e.2 + G.w e.2 e.1) :=
      Finset.sum_nonneg fun e _ => add_nonneg (G.v_nonneg e.1 e.2) (G.w_nonneg e.2 e.1)
    linarith
  have hE₁ : ∑ e ∈ E₁, (G.v e.1 e.2 + G.w e.2 e.1) ≤
      (1 / α) * ((μ + 1) / μ) * ∑ i : L, G.leftVal M i := by
    have hpt : ∀ e ∈ E₁, G.v e.1 e.2 + G.w e.2 e.1 ≤
        (1 / α) * ((μ + 1) / μ) * G.leftVal M e.1 := by
      intro e he
      obtain ⟨heM, hv⟩ := Finset.mem_filter.mp he
      have hcomp := (G.isMatching_iff.mp hopt.1) e.1 e.2 (mem_edgeFinset.mp heM)
      have hsum := hb.sum_le_mul_v hμ hcomp
      have hv' : G.v e.1 e.2 ≤ (1 / α) * G.leftVal M e.1 := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀ hα, mul_comm]
        exact hv
      calc
        G.v e.1 e.2 + G.w e.2 e.1 ≤ (μ + 1) / μ * G.v e.1 e.2 := hsum
        _ ≤ (μ + 1) / μ * ((1 / α) * G.leftVal M e.1) :=
          mul_le_mul_of_nonneg_left hv' (div_nonneg hμ1.le hμ.le)
        _ = (1 / α) * ((μ + 1) / μ) * G.leftVal M e.1 := by ring
    calc
      ∑ e ∈ E₁, (G.v e.1 e.2 + G.w e.2 e.1)
          ≤ ∑ e ∈ E₁, (1 / α) * ((μ + 1) / μ) * G.leftVal M e.1 := Finset.sum_le_sum hpt
      _ = (1 / α) * ((μ + 1) / μ) * ∑ e ∈ E₁, G.leftVal M e.1 := (Finset.mul_sum _ _ _).symm
      _ ≤ (1 / α) * ((μ + 1) / μ) * ∑ i : L, G.leftVal M i := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hinj : Set.InjOn Prod.fst (E₁ : Set (L × R)) := by
          intro e₁ he₁ e₂ he₂ heq
          have h1 := mem_edgeFinset.mp (Finset.mem_filter.mp he₁).1
          have h2 := mem_edgeFinset.mp (Finset.mem_filter.mp he₂).1
          have h3 : some e₁.2 = some e₂.2 := by rw [← h1, heq, h2]
          exact Prod.ext heq (Option.some.inj h3)
        rw [← Finset.sum_image hinj]
        exact Finset.sum_le_univ_sum_of_nonneg fun i => G.leftVal_nonneg M i
  have hE₂ : ∑ e ∈ E₂, (G.v e.1 e.2 + G.w e.2 e.1) ≤
      (1 / α) * ((μ + 1) / μ) * ∑ j : R, G.rightVal M j := by
    have hpt : ∀ e ∈ E₂, G.v e.1 e.2 + G.w e.2 e.1 ≤
        (1 / α) * ((μ + 1) / μ) * G.rightVal M e.2 := by
      intro e he
      obtain ⟨heM, hw⟩ := Finset.mem_filter.mp he
      have hcomp := (G.isMatching_iff.mp hopt.1) e.1 e.2 (mem_edgeFinset.mp heM)
      have hsum := hb.sum_le_mul_w hμ hcomp
      have hw' : G.w e.2 e.1 ≤ (1 / α) * G.rightVal M e.2 := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀ hα, mul_comm]
        exact hw
      calc
        G.v e.1 e.2 + G.w e.2 e.1 ≤ (μ + 1) / μ * G.w e.2 e.1 := hsum
        _ ≤ (μ + 1) / μ * ((1 / α) * G.rightVal M e.2) :=
          mul_le_mul_of_nonneg_left hw' (div_nonneg hμ1.le hμ.le)
        _ = (1 / α) * ((μ + 1) / μ) * G.rightVal M e.2 := by ring
    calc
      ∑ e ∈ E₂, (G.v e.1 e.2 + G.w e.2 e.1)
          ≤ ∑ e ∈ E₂, (1 / α) * ((μ + 1) / μ) * G.rightVal M e.2 := Finset.sum_le_sum hpt
      _ = (1 / α) * ((μ + 1) / μ) * ∑ e ∈ E₂, G.rightVal M e.2 := (Finset.mul_sum _ _ _).symm
      _ ≤ (1 / α) * ((μ + 1) / μ) * ∑ j : R, G.rightVal M j := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hinj : Set.InjOn Prod.snd (E₂ : Set (L × R)) := by
          intro e₁ he₁ e₂ he₂ heq
          have h1 := Mopt.eq_some_iff.mpr (mem_edgeFinset.mp (Finset.mem_filter.mp he₁).1)
          have h2 := Mopt.eq_some_iff.mpr (mem_edgeFinset.mp (Finset.mem_filter.mp he₂).1)
          have h3 : some e₁.1 = some e₂.1 := by rw [← h1, heq, h2]
          exact Prod.ext (Option.some.inj h3) heq
        rw [← Finset.sum_image hinj]
        exact Finset.sum_le_univ_sum_of_nonneg fun j => G.rightVal_nonneg M j
  have htotal : G.socialWelfare Mopt ≤ (1 / α) * ((μ + 1) / μ) * G.socialWelfare M := by
    rw [G.socialWelfare_eq_sum_leftVal_add_rightVal M, mul_add]
    linarith
  have hpos : 0 < α * (μ / (μ + 1)) := by positivity
  have hmul := mul_le_mul_of_nonneg_left htotal hpos.le
  have hcancel : α * (μ / (μ + 1)) * ((1 / α) * ((μ + 1) / μ) * G.socialWelfare M) =
      G.socialWelfare M := by
    field_simp [hα.ne', hμ.ne', hμ1.ne']
  linarith

end PreferenceGraph

/-! ### Figure 1 and Proposition 1(b): Tightness Upper Bound -/

private theorem fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  omega

/-- The 2-by-2 preference graph from Figure 1 (`fig:SQM_mu`, `main.tex:133-160`) with parameters
$\mu > 0$ and $\varepsilon > 0$:
* $(i_1, j_1) = (0, 0)$ with valuations $(\frac{1}{2\mu}, \frac{1}{2})$,
* $(i_2, j_2) = (1, 1)$ with valuations $(\frac{1}{2}, \frac{1}{2\mu})$,
* $(i_2, j_1) = (1, 0)$ with valuations $(\frac{1+\varepsilon}{2}, \frac{1+\varepsilon}{2})$,
* $(i_1, j_2) = (0, 1)$ incompatible $(0, 0)$. -/
noncomputable def tradeoffExample (μ ε : ℝ) (hμ : 0 < μ) (hε : 0 < ε) :
    PreferenceGraph (Fin 2) (Fin 2) where
  v i j :=
    match i, j with
    | 0, 0 => 1 / (2 * μ)
    | 0, 1 => 0
    | 1, 0 => (1 + ε) / 2
    | 1, 1 => 1 / 2
  w j i :=
    match j, i with
    | 0, 0 => 1 / 2
    | 0, 1 => (1 + ε) / 2
    | 1, 0 => 0
    | 1, 1 => 1 / (2 * μ)
  v_nonneg i j := by
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;> positivity
  w_nonneg j i := by
    rcases fin2_cases j with rfl | rfl <;> rcases fin2_cases i with rfl | rfl <;> positivity

/-- The optimal matching `{(i₁, j₁), (i₂, j₂)}` in Figure 1 (`main.tex:165, 399`). -/
def tradeoffOptMatching : Fin 2 ≃. Fin 2 := (Equiv.refl (Fin 2)).toPEquiv

/-- The unique $\alpha$-stable matching `{(i₂, j₁)}` in Figure 1 (`main.tex:165, 399`). -/
def tradeoffStableMatching : Fin 2 ≃. Fin 2 := PEquiv.single (1 : Fin 2) (0 : Fin 2)

/-- Figure 1 has compatible edges (in particular `(0, 0)`). -/
theorem tradeoffExample_nonemptyEdges {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε) :
    (tradeoffExample μ ε hμ hε).NonemptyEdges := by
  rw [PreferenceGraph.nonemptyEdges_iff]
  refine ⟨0, 0, (PreferenceGraph.isCompatible_iff _).mpr ⟨?_, ?_⟩⟩
  · change 1 / (2 * μ) ≠ 0
    positivity
  · change (1 / 2 : ℝ) ≠ 0
    norm_num

/-- Figure 1 has $\mu$-bounded valuations for every $\mu \in (0, 1]$ and $\varepsilon > 0$. -/
theorem tradeoffExample_isMuBounded {μ ε : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hε : 0 < ε) :
    (tradeoffExample μ ε hμ0 hε).IsMuBounded μ := by
  rw [PreferenceGraph.isMuBounded_iff]
  intro i j hcomp
  rw [PreferenceGraph.isCompatible_iff] at hcomp
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
  · simp only [tradeoffExample]
    constructor
    · rw [le_div_iff₀ (by positivity)]
      nlinarith
    · field_simp [hμ0.ne']
      rfl
  · exfalso
    exact hcomp.1 rfl
  · simp only [tradeoffExample]
    constructor
    · nlinarith
    · rw [le_div_iff₀ hμ0]
      nlinarith
  · simp only [tradeoffExample]
    constructor
    · field_simp [hμ0.ne']
      rfl
    · rw [le_div_iff₀ hμ0, le_div_iff₀ (by positivity)]
      nlinarith

/-- Social welfare of the optimal matching `{(i₁, j₁), (i₂, j₂)}` in Figure 1 is `1 + 1 / μ`. -/
theorem tradeoffExample_socialWelfare_opt {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε) :
    (tradeoffExample μ ε hμ hε).socialWelfare tradeoffOptMatching = 1 + 1 / μ := by
  rw [PreferenceGraph.socialWelfare_eq_sum_left, Fin.sum_univ_two]
  simp only [tradeoffOptMatching, Equiv.toPEquiv_apply, Equiv.refl_apply, tradeoffExample]
  field_simp [hμ.ne']
  ring

/-- Social welfare of the matching `{(i₂, j₁)}` in Figure 1 is `1 + ε`. -/
theorem tradeoffExample_socialWelfare_stable {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε) :
    (tradeoffExample μ ε hμ hε).socialWelfare tradeoffStableMatching = 1 + ε := by
  rw [tradeoffStableMatching, PreferenceGraph.socialWelfare_single]
  simp only [tradeoffExample]
  ring

/-- In Figure 1, when `ε < 1 / μ`, `{(i₁, j₁), (i₂, j₂)}` is a social-welfare optimal matching. -/
theorem tradeoffExample_isOptimalMatching {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε)
    (hε_lt : ε < 1 / μ) :
    (tradeoffExample μ ε hμ hε).IsOptimalMatching tradeoffOptMatching := by
  rw [PreferenceGraph.isOptimalMatching_iff]
  refine ⟨?_, ?_⟩
  · rw [PreferenceGraph.isMatching_iff]
    intro i j hij
    simp only [tradeoffOptMatching, Equiv.toPEquiv_apply, Equiv.refl_apply,
      Option.some.injEq] at hij
    subst hij
    rw [PreferenceGraph.isCompatible_iff]
    rcases fin2_cases i with rfl | rfl
    · exact ⟨by change 1 / (2 * μ) ≠ 0; positivity, by change (1 / 2 : ℝ) ≠ 0; norm_num⟩
    · exact ⟨by change (1 / 2 : ℝ) ≠ 0; norm_num, by change 1 / (2 * μ) ≠ 0; positivity⟩
  · intro M hM
    rw [PreferenceGraph.isMatching_iff] at hM
    rw [tradeoffExample_socialWelfare_opt, PreferenceGraph.socialWelfare_eq_sum_left,
      Fin.sum_univ_two]
    cases h0 : M 0 with
    | none =>
      cases h1 : M 1 with
      | none =>
        simp only [zero_add]
        positivity
      | some j1 =>
        rcases fin2_cases j1 with rfl | rfl
        · simp only [tradeoffExample, zero_add]
          linarith
        · simp only [tradeoffExample, zero_add]
          have hpos : 0 < 1 / (2 * μ) := by positivity
          have heq : 1 / 2 + 1 / (2 * μ) = (1 + 1 / μ) / 2 := by
            field_simp [hμ.ne']
          linarith
    | some j0 =>
      rcases fin2_cases j0 with rfl | rfl
      · cases h1 : M 1 with
        | none =>
          simp only [tradeoffExample, add_zero]
          have hpos : 0 < 1 / (2 * μ) := by positivity
          have heq : 1 / (2 * μ) + 1 / 2 = (1 + 1 / μ) / 2 := by
            field_simp [hμ.ne']
            ring
          linarith
        | some j1 =>
          rcases fin2_cases j1 with rfl | rfl
          · exfalso
            exact absurd (M.inj h0 h1) (by decide)
          · simp only [tradeoffExample]
            have heq : 1 / (2 * μ) + 1 / 2 + (1 / 2 + 1 / (2 * μ)) = 1 + 1 / μ := by
              field_simp [hμ.ne']
              ring
            linarith
      · exfalso
        exact ((PreferenceGraph.isCompatible_iff _).mp (hM 0 1 h0)).1 rfl

/-- In Figure 1, when $\varepsilon > \frac{1}{\alpha} - 1$ and $\alpha \in (0, 1]$, the matching
`{(i₂, j₁)}` is the unique $\alpha$-stable matching (`main.tex:165, 399`). -/
theorem tradeoffExample_isAlphaStable_iff {μ ε α : ℝ} (hμ : 0 < μ) (hε : 0 < ε)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hε_gt : 1 / α - 1 < ε) (M : Fin 2 ≃. Fin 2) :
    (tradeoffExample μ ε hμ hε).IsAlphaStable α M ↔ M = tradeoffStableMatching := by
  have hcomp00 : (tradeoffExample μ ε hμ hε).IsCompatible 0 0 :=
    (PreferenceGraph.isCompatible_iff _).mpr
      ⟨by change 1 / (2 * μ) ≠ 0; positivity, by change (1 / 2 : ℝ) ≠ 0; norm_num⟩
  have hcomp11 : (tradeoffExample μ ε hμ hε).IsCompatible 1 1 :=
    (PreferenceGraph.isCompatible_iff _).mpr
      ⟨by change (1 / 2 : ℝ) ≠ 0; norm_num, by change 1 / (2 * μ) ≠ 0; positivity⟩
  have hcomp10 : (tradeoffExample μ ε hμ hε).IsCompatible 1 0 :=
    (PreferenceGraph.isCompatible_iff _).mpr
      ⟨by change (1 + ε) / 2 ≠ 0; positivity, by change (1 + ε) / 2 ≠ 0; positivity⟩
  constructor
  · intro hM
    have hmax := (PreferenceGraph.isMaximal_iff _).mp (hM.isMaximal hα0)
    have hM' := (PreferenceGraph.isAlphaStable_iff _).mp hM
    cases h0 : M 0 with
    | none =>
      cases h1 : M 1 with
      | none =>
        exfalso
        have hsym0 : M.symm 0 = none := by
          cases hs : M.symm 0 with
          | none => rfl
          | some i =>
            have hi := M.eq_some_iff.mp hs
            rcases fin2_cases i with rfl | rfl
            · rw [h0] at hi; cases hi
            · rw [h1] at hi; cases hi
        exact hmax.2 0 0 hcomp00 h0 hsym0
      | some j1 =>
        rcases fin2_cases j1 with rfl | rfl
        · ext i
          rcases fin2_cases i with rfl | rfl
          · simp [tradeoffStableMatching, PEquiv.single_apply_of_ne, h0]
          · simp [tradeoffStableMatching, PEquiv.single_apply, h1]
        · exfalso
          have hsym0 : M.symm 0 = none := by
            cases hs : M.symm 0 with
            | none => rfl
            | some i =>
              have hi := M.eq_some_iff.mp hs
              rcases fin2_cases i with rfl | rfl
              · rw [h0] at hi; cases hi
              · rw [h1] at hi; cases hi
          exact hmax.2 0 0 hcomp00 h0 hsym0
    | some j0 =>
      rcases fin2_cases j0 with rfl | rfl
      · cases h1 : M 1 with
        | none =>
          exfalso
          have hsym1 : M.symm 1 = none := by
            cases hs : M.symm 1 with
            | none => rfl
            | some i =>
              have hi := M.eq_some_iff.mp hs
              rcases fin2_cases i with rfl | rfl
              · rw [h0] at hi; cases hi
              · rw [h1] at hi; cases hi
          exact hmax.2 1 1 hcomp11 h1 hsym1
        | some j1 =>
          rcases fin2_cases j1 with rfl | rfl
          · exfalso
            exact absurd (M.inj h0 h1) (by decide)
          · exfalso
            refine hM'.2 1 0 ((PreferenceGraph.isAlphaBlocking_iff _).mpr ⟨hcomp10, ?_, ?_⟩)
            · rw [PreferenceGraph.leftVal_of_eq_some _ h1]
              simp only [tradeoffExample]
              have hmul : 1 < α * (1 + ε) := by
                have h1' : 1 / α < 1 + ε := by linarith
                have h2' := mul_lt_mul_of_pos_left h1' hα0
                rwa [mul_one_div_cancel hα0.ne'] at h2'
              linarith
            · rw [PreferenceGraph.rightVal_of_eq_some _ (M.eq_some_iff.mpr h0)]
              simp only [tradeoffExample]
              have hmul : 1 < α * (1 + ε) := by
                have h1' : 1 / α < 1 + ε := by linarith
                have h2' := mul_lt_mul_of_pos_left h1' hα0
                rwa [mul_one_div_cancel hα0.ne'] at h2'
              linarith
      · exfalso
        exact ((PreferenceGraph.isCompatible_iff _).mp
          ((PreferenceGraph.isMatching_iff _).mp hM'.1 0 1 h0)).1 rfl
  · rintro rfl
    rw [PreferenceGraph.isAlphaStable_iff]
    refine ⟨PreferenceGraph.isMatching_single _ hcomp10, fun i j hblk => ?_⟩
    rw [PreferenceGraph.isAlphaBlocking_iff] at hblk
    obtain ⟨hcomp, hv, hw⟩ := hblk
    have hm1 : tradeoffStableMatching 1 = some 0 := PEquiv.single_apply 1 0
    have hms0 : tradeoffStableMatching.symm 0 = some 1 := tradeoffStableMatching.eq_some_iff.mpr hm1
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
    · rw [PreferenceGraph.rightVal_of_eq_some _ hms0] at hw
      simp only [tradeoffExample] at hw
      nlinarith
    · exact ((PreferenceGraph.isCompatible_iff _).mp hcomp).1 rfl
    · exact (tradeoffExample μ ε hμ hε).not_isAlphaBlocking_of_mem hα1 hm1
        ((PreferenceGraph.isAlphaBlocking_iff _).mpr ⟨hcomp, hv, hw⟩)
    · rw [PreferenceGraph.leftVal_of_eq_some _ hm1] at hv
      simp only [tradeoffExample] at hv
      nlinarith

/-- **Figure 1 (`fig:SQM_mu`, `main.tex:163-168`)**: for every $\mu \in (0, 1]$ and
$0 < \varepsilon < 1 / \mu$, the unique stable ($1$-stable) matching of Figure 1 has efficiency
ratio $(1 + \varepsilon) \cdot \frac{\mu}{\mu + 1}$. -/
theorem fig_sqm_mu_stable_efficiency {μ ε : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hε0 : 0 < ε) (hε_lt : ε < 1 / μ) :
    let G := tradeoffExample μ ε hμ0 hε0
    G.IsMuBounded μ ∧ G.NonemptyEdges ∧
      (∀ M, G.IsStable M ↔ M = tradeoffStableMatching) ∧
      G.IsGammaEfficient ((1 + ε) * (μ / (μ + 1))) tradeoffStableMatching := by
  intro G
  have hμ1' : 0 < μ + 1 := by linarith
  have hcomp10 : G.IsCompatible 1 0 :=
    (PreferenceGraph.isCompatible_iff _).mpr
      ⟨by change (1 + ε) / 2 ≠ 0; positivity, by change (1 + ε) / 2 ≠ 0; positivity⟩
  refine ⟨tradeoffExample_isMuBounded hμ0 hμ1 hε0,
    tradeoffExample_nonemptyEdges hμ0 hε0,
    fun M => by
      rw [G.isStable_iff_isAlphaStable_one]
      exact tradeoffExample_isAlphaStable_iff hμ0 hε0 zero_lt_one le_rfl (by linarith) M,
    (G.isGammaEfficient_iff).mpr ⟨PreferenceGraph.isMatching_single _ hcomp10,
      fun Mopt hopt => ?_⟩⟩
  have heq : G.socialWelfare Mopt = 1 + 1 / μ := by
    rw [hopt.socialWelfare_eq (tradeoffExample_isOptimalMatching hμ0 hε0 hε_lt),
      tradeoffExample_socialWelfare_opt]
  rw [heq, tradeoffExample_socialWelfare_stable]
  field_simp [hμ0.ne', hμ1'.ne']

/-- **Proposition 1(b) (`prop:bounds1`, `main.tex:375, 397-402`)**: for $\mu \in (0, 1]$,
$\alpha \in (\frac{\mu}{\mu+1}, 1]$, and $\delta > 0$, there exists a nonempty $\mu$-bounded
preference graph `G` such that every $\alpha$-stable matching achieves strictly less than a
$(\frac{1}{\alpha} \cdot \frac{\mu}{\mu+1} + \delta)$ fraction of the optimal social welfare, and
hence no $(\frac{1}{\alpha} \cdot \frac{\mu}{\mu+1} + \delta)$-efficient $\alpha$-stable matching
exists. -/
theorem not_exists_efficient_alphaStable_above_bound {μ α δ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hα_gt : μ / (μ + 1) < α) (hα1 : α ≤ 1) (hδ : 0 < δ) :
    ∃ G : PreferenceGraph (Fin 2) (Fin 2),
      G.NonemptyEdges ∧ G.IsMuBounded μ ∧
      (∀ M Mopt, G.IsAlphaStable α M → G.IsOptimalMatching Mopt →
        G.socialWelfare M < (1 / α * (μ / (μ + 1)) + δ) * G.socialWelfare Mopt) ∧
      ¬ ∃ M, G.IsAlphaStable α M ∧
        G.IsGammaEfficient (1 / α * (μ / (μ + 1)) + δ) M := by
  have hμ1' : 0 < μ + 1 := by linarith
  have hα0 : 0 < α := lt_trans (div_pos hμ0 hμ1') hα_gt
  have hgap : 0 < 1 / μ - (1 / α - 1) := by
    have h1 : 1 / α < (μ + 1) / μ := by
      rw [one_div, inv_lt_comm₀ hα0 (div_pos hμ1' hμ0)]
      have heq : ((μ + 1) / μ)⁻¹ = μ / (μ + 1) := by field_simp [hμ0.ne', hμ1'.ne']
      linarith
    have heq2 : (μ + 1) / μ = 1 + 1 / μ := by field_simp [hμ0.ne']
    linarith
  have hδgap : 0 < (1 + 1 / μ) * δ := by positivity
  let m := min ((1 + 1 / μ) * δ) (1 / μ - (1 / α - 1))
  have hm_pos : 0 < m := lt_min hδgap hgap
  let ε' : ℝ := m / 2
  have hε'_pos : 0 < ε' := half_pos hm_pos
  have hε'_lt1 : ε' < (1 + 1 / μ) * δ := by
    have hle : m ≤ (1 + 1 / μ) * δ := min_le_left _ _
    have hdef : ε' = m / 2 := rfl
    linarith
  have hε'_lt2 : ε' < 1 / μ - (1 / α - 1) := by
    have hle : m ≤ 1 / μ - (1 / α - 1) := min_le_right _ _
    have hdef : ε' = m / 2 := rfl
    linarith
  let ε : ℝ := 1 / α - 1 + ε'
  have h1α : 1 ≤ 1 / α := (one_le_div hα0).mpr hα1
  have hε_pos : 0 < ε := by
    have hdef : ε = 1 / α - 1 + ε' := rfl
    linarith
  have hε_gt : 1 / α - 1 < ε := by
    have hdef : ε = 1 / α - 1 + ε' := rfl
    linarith
  have hε_lt : ε < 1 / μ := by
    have hdef : ε = 1 / α - 1 + ε' := rfl
    linarith
  let G := tradeoffExample μ ε hμ0 hε_pos
  have hopt0 : G.IsOptimalMatching tradeoffOptMatching :=
    tradeoffExample_isOptimalMatching hμ0 hε_pos hε_lt
  have hstrict : ∀ M Mopt, G.IsAlphaStable α M → G.IsOptimalMatching Mopt →
      G.socialWelfare M < (1 / α * (μ / (μ + 1)) + δ) * G.socialWelfare Mopt := by
    intro M Mopt hM hopt
    have hMeq : M = tradeoffStableMatching :=
      (tradeoffExample_isAlphaStable_iff hμ0 hε_pos hα0 hα1 hε_gt M).mp hM
    subst hMeq
    rw [hopt.socialWelfare_eq hopt0, tradeoffExample_socialWelfare_opt,
      tradeoffExample_socialWelfare_stable]
    have hident : (1 / α * (μ / (μ + 1)) + δ) * (1 + 1 / μ) =
        1 / α + (1 + 1 / μ) * δ := by
      field_simp [hα0.ne', hμ0.ne', hμ1'.ne']
    rw [hident]
    change 1 + (1 / α - 1 + ε') < 1 / α + (1 + 1 / μ) * δ
    linarith
  refine ⟨G, tradeoffExample_nonemptyEdges hμ0 hε_pos,
    tradeoffExample_isMuBounded hμ0 hμ1 hε_pos, hstrict, ?_⟩
  rintro ⟨M, hM, heff⟩
  have hlt := hstrict M tradeoffOptMatching hM hopt0
  have heq := ((G.isGammaEfficient_iff).mp heff).2 tradeoffOptMatching hopt0
  linarith

end Papers.arxiv_2607_17949
