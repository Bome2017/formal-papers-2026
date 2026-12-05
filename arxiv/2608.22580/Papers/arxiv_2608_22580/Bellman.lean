module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Alkhozaae, Julio D. Rossi, Aelson
   Sobral, José Miguel Urbano, "The Monge--Ampère equation on graphs", arXiv:2608.22580,
   https://arxiv.org/abs/2608.22580. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2608_22580.Operators

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue

/-!
# Bellman Formulation of the Inhomogeneous Graph Monge–Ampère Equation

This module formalizes Section 3 and Subsection 3.1 of Alkhozaae, Rossi, Sobral, and Urbano,
*The Monge--Ampère equation on graphs* (`arXiv:2608.22580`).

## Main declarations

- `Papers.arxiv_2608_22580.WeightSimplex`: the positive weight simplex
  $\mathcal{A}_d = \{\alpha \in (0,\infty)^d : \prod_{i=1}^d \alpha_i = 1\}$.
- `Papers.arxiv_2608_22580.BoundedWeightSimplex`: the bounded weight class
  $\mathcal{A}_d(\theta) = \{\alpha \in \mathcal{A}_d : \alpha_i \le \theta\}$.
- `Papers.arxiv_2608_22580.geomMean_mul_eq_iInf_weightSimplex`: the optimized AM–GM identity
  $d \left(\prod_{i=1}^d a_i\right)^{1/d} =
  \inf_{\alpha \in \mathcal{A}_d} \sum_{i=1}^d \alpha_i a_i$.
- `Papers.arxiv_2608_22580.bellmanQuotient` and `Papers.arxiv_2608_22580.bellmanOp`: the
  Bellman quotient $\mathcal{Q}_z(x;\alpha)$ and Bellman operator $F[z](x)$.
- `Papers.arxiv_2608_22580.scalarBellmanRoot`: the unique root $t < \min_i h_i$ of
  $\prod_{i=1}^d (h_i - t) = F$.
- `Papers.arxiv_2608_22580.inf_weighted_eigenvalue_eq_bounded`: Proposition 3.1 restricting the
  Bellman minimization to $\mathcal{A}_{n/2}(\theta)$ and establishing attainment.
- `Papers.arxiv_2608_22580.exists_weightSimplex_bellmanOp_eq`: Lemma 3.2 showing attainment of
  $F[u](x) = \mathcal{Q}_u(x;\alpha^*)$ for some $\alpha^* \in \mathcal{A}_{n/2}$.
- `Papers.arxiv_2608_22580.bellmanOp_fixed_iff_isStrictlyGraphConvexOn_and_graphMongeAmpere_eq`:
  Theorem 3.3 proving equivalence between $u = F[u]$ and strict graph convexity with
  $\mathcal{M}[u] = f$.

## Source correspondence

- Section 3: Equations (3.1), (3.2), (3.3), and (3.4).
- Subsection 3.1: Proposition 3.1, Lemma 3.2, and Theorem 3.3 (Equation (3.6)).
-/

@[expose] public section

namespace Papers.arxiv_2608_22580

section WeightSimplex

private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- The positive weight simplex
$\mathcal{A}_d = \{\alpha \in (0,\infty)^d : \prod_{i=1}^d \alpha_i = 1\}$. -/
def WeightSimplex (d : ℕ) : Type :=
  {α : Fin d → ℝ // (∀ i, 0 < α i) ∧ ∏ i, α i = 1}

/-- Extensionality for `WeightSimplex`. -/
@[ext]
theorem WeightSimplex.ext {d : ℕ} {α β : WeightSimplex d} (h : ∀ i, α.1 i = β.1 i) :
    α = β :=
  Subtype.ext (funext h)

/-- The uniform weight vector `(1, ..., 1)` in `WeightSimplex d`. -/
def WeightSimplex.one (d : ℕ) : WeightSimplex d :=
  ⟨fun _ ↦ 1, ⟨fun _ ↦ zero_lt_one, Finset.prod_const_one⟩⟩

instance (d : ℕ) : Nonempty (WeightSimplex d) :=
  ⟨WeightSimplex.one d⟩

/-- Every coordinate of `α : WeightSimplex d` is strictly positive. -/
theorem WeightSimplex.pos {d : ℕ} (α : WeightSimplex d) (i : Fin d) : 0 < α.1 i :=
  α.2.1 i

/-- The product of all coordinates of `α : WeightSimplex d` equals `1`. -/
theorem WeightSimplex.prod_eq_one {d : ℕ} (α : WeightSimplex d) : ∏ i, α.1 i = 1 :=
  α.2.2

/-- The sum of coordinates of `α : WeightSimplex d` is at least `d`. -/
theorem WeightSimplex.sum_ge_card {d : ℕ} (hd : 1 ≤ d) (α : WeightSimplex d) :
    (d : ℝ) ≤ ∑ i, α.1 i := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  have hgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ : Fin d ↦ (1 : ℝ) / d) α.1
    (fun _ _ ↦ by positivity)
    (by simp [hd_ne])
    (fun i _ ↦ (α.pos i).le)
  have hprod : (∏ i : Fin d, α.1 i ^ ((1 : ℝ) / d)) = (∏ i : Fin d, α.1 i) ^ ((1 : ℝ) / d) :=
    (finset_prod_rpow Finset.univ α.1 (fun i _ ↦ (α.pos i).le) ((1 : ℝ) / d)).symm
  rw [hprod, α.prod_eq_one, Real.one_rpow] at hgm
  simp only [one_div, ← Finset.mul_sum] at hgm
  simpa using (le_inv_mul_iff₀ hd_pos).mp hgm

/-- The sum of coordinates of `α : WeightSimplex d` is strictly positive for `1 ≤ d`. -/
theorem WeightSimplex.sum_pos {d : ℕ} (hd : 1 ≤ d) (α : WeightSimplex d) :
    0 < ∑ i, α.1 i := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  linarith [α.sum_ge_card hd]

/-- The bounded positive weight class
$\mathcal{A}_d(\theta) = \{\alpha \in \mathcal{A}_d : \forall i,\, \alpha_i \le \theta\}$. -/
def BoundedWeightSimplex (d : ℕ) (θ : ℝ) : Type :=
  {α : WeightSimplex d // ∀ i, α.1 i ≤ θ}

/-- Extensionality for `BoundedWeightSimplex`. -/
@[ext]
theorem BoundedWeightSimplex.ext {d : ℕ} {θ : ℝ} {α β : BoundedWeightSimplex d θ}
    (h : ∀ i, α.1.1 i = β.1.1 i) : α = β :=
  Subtype.ext (WeightSimplex.ext h)

/-- Weighted AM–GM lower bound on `WeightSimplex d`:
$d \left(\prod_{i=1}^d a_i\right)^{1/d} \le \sum_{i=1}^d \alpha_i a_i$ for all $a_i \ge 0$
and $\alpha \in \mathcal{A}_d$. -/
theorem geomMean_mul_le_sum_weightSimplex {d : ℕ} (hd : 1 ≤ d) {a : Fin d → ℝ}
    (ha : ∀ i, 0 ≤ a i) (α : WeightSimplex d) :
    (d : ℝ) * (∏ i, a i) ^ ((1 : ℝ) / d) ≤ ∑ i, α.1 i * a i := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  have hy_nonneg : ∀ i, 0 ≤ α.1 i * a i := fun i ↦ mul_nonneg (α.pos i).le (ha i)
  have hgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ : Fin d ↦ (1 : ℝ) / d) (fun i ↦ α.1 i * a i)
    (fun _ _ ↦ by positivity)
    (by simp [hd_ne])
    (fun i _ ↦ hy_nonneg i)
  have hprod : (∏ i : Fin d, (α.1 i * a i) ^ ((1 : ℝ) / d)) =
      (∏ i : Fin d, α.1 i * a i) ^ ((1 : ℝ) / d) :=
    (finset_prod_rpow Finset.univ (fun i ↦ α.1 i * a i)
      (fun i _ ↦ hy_nonneg i) ((1 : ℝ) / d)).symm
  rw [hprod, Finset.prod_mul_distrib, α.prod_eq_one, one_mul] at hgm
  simp only [one_div, ← Finset.mul_sum] at hgm
  exact (le_inv_mul_iff₀ hd_pos).mp (by simpa using hgm)

/-- Attainment in the weighted AM–GM identity when all $a_i > 0$. -/
theorem exists_weightSimplex_sum_eq_geomMean_mul {d : ℕ} (hd : 1 ≤ d) {a : Fin d → ℝ}
    (ha : ∀ i, 0 < a i) :
    ∃ α : WeightSimplex d,
      (∀ i, α.1 i = (∏ j, a j) ^ ((1 : ℝ) / d) / a i) ∧
      ∑ i, α.1 i * a i = (d : ℝ) * (∏ i, a i) ^ ((1 : ℝ) / d) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  have hprod_pos : 0 < ∏ j : Fin d, a j := Finset.prod_pos fun j _ ↦ ha j
  set g : ℝ := (∏ j : Fin d, a j) ^ ((1 : ℝ) / d)
  have hg_pos : 0 < g := Real.rpow_pos_of_pos hprod_pos _
  have hg_pow : g ^ d = ∏ j : Fin d, a j := by
    rw [← Real.rpow_natCast g d, ← Real.rpow_mul hprod_pos.le]
    simp [hd_ne]
  let α : WeightSimplex d :=
    { val := fun i ↦ g / a i
      property := ⟨fun i ↦ div_pos hg_pos (ha i), by
        rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hg_pow]
        exact div_self hprod_pos.ne'⟩ }
  refine ⟨α, fun _ ↦ rfl, ?_⟩
  have hterm : ∀ i : Fin d, α.1 i * a i = g := fun i ↦ div_mul_cancel₀ g (ha i).ne'
  simp [hterm]

/-- Equation `\eqref{eq:infmean}`: for any $a_1, \dots, a_d \ge 0$ with $d \ge 1$,
$$d \left(\prod_{i=1}^d a_i\right)^{1/d} =
\inf_{\alpha \in \mathcal{A}_d} \sum_{i=1}^d \alpha_i a_i.$$ -/
theorem geomMean_mul_eq_iInf_weightSimplex {d : ℕ} (hd : 1 ≤ d) {a : Fin d → ℝ}
    (ha : ∀ i, 0 ≤ a i) :
    (d : ℝ) * (∏ i, a i) ^ ((1 : ℝ) / d) =
      sInf (Set.range fun α : WeightSimplex d ↦ ∑ i, α.1 i * a i) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hbdd : BddBelow (Set.range fun α : WeightSimplex d ↦ ∑ i, α.1 i * a i) := by
    refine ⟨(d : ℝ) * (∏ i, a i) ^ ((1 : ℝ) / d), ?_⟩
    rintro _ ⟨α, rfl⟩
    exact geomMean_mul_le_sum_weightSimplex hd ha α
  apply le_antisymm
  · refine le_csInf ⟨_, ⟨WeightSimplex.one d, rfl⟩⟩ ?_
    rintro _ ⟨α, rfl⟩
    exact geomMean_mul_le_sum_weightSimplex hd ha α
  · by_cases hall : ∀ i, 0 < a i
    · obtain ⟨α, _, heq⟩ := exists_weightSimplex_sum_eq_geomMean_mul hd hall
      exact heq ▸ csInf_le hbdd ⟨α, rfl⟩
    · push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      have hai₀ : a i₀ = 0 := le_antisymm hi₀ (ha i₀)
      have hprod0 : ∏ i : Fin d, a i = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) hai₀
      rw [hprod0, Real.zero_rpow (by positivity), mul_zero]
      by_cases hd1 : d = 1
      · subst hd1
        have h0 : a 0 = 0 := by simpa [Fin.eq_zero i₀] using hai₀
        have hsum0 : ∑ i : Fin 1, (WeightSimplex.one 1).1 i * a i = 0 := by
          rw [Fin.sum_univ_one]
          simp [h0]
        have hmem := csInf_le hbdd ⟨WeightSimplex.one 1, rfl⟩
        dsimp only at hmem
        linarith
      · have hd2 : 2 ≤ d := by omega
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        let S : ℝ := ∑ i : Fin d, a i
        have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ ha i
        let R : ℝ := (S + 1) / ε
        have hR_pos : 0 < R := by positivity
        let α : WeightSimplex d :=
          { val := fun i ↦ if i = i₀ then R ^ (d - 1) else R⁻¹
            property := ⟨fun i ↦ by dsimp only; split_ifs <;> positivity, by
              have hsplit := Finset.mul_prod_erase Finset.univ
                (fun i : Fin d ↦ if i = i₀ then R ^ (d - 1) else R⁻¹) (Finset.mem_univ i₀)
              rw [← hsplit]
              simp only [↓reduceIte]
              have herase : ∏ i ∈ Finset.univ.erase i₀,
                  (if i = i₀ then R ^ (d - 1) else R⁻¹) =
                  ∏ _i ∈ Finset.univ.erase i₀, R⁻¹ := by
                refine Finset.prod_congr rfl fun i hi ↦ ?_
                simp [Finset.ne_of_mem_erase hi]
              rw [herase, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
                Finset.card_univ, Fintype.card_fin]
              rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hR_pos.ne')]⟩ }
        have hsum_le : ∑ i : Fin d, α.1 i * a i ≤ ε := by
          have hsplit := Finset.add_sum_erase Finset.univ (fun i : Fin d ↦ α.1 i * a i)
            (Finset.mem_univ i₀)
          rw [← hsplit]
          have h0 : α.1 i₀ * a i₀ = 0 := by simp [hai₀]
          rw [h0, zero_add]
          have herase : ∑ i ∈ Finset.univ.erase i₀, α.1 i * a i =
              R⁻¹ * ∑ i ∈ Finset.univ.erase i₀, a i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            simp [α, Finset.ne_of_mem_erase hi]
          rw [herase]
          have hsub : ∑ i ∈ Finset.univ.erase i₀, a i ≤ S :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
              (fun i _ _ ↦ ha i)
          calc
            R⁻¹ * ∑ i ∈ Finset.univ.erase i₀, a i ≤ R⁻¹ * S :=
              mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr hR_pos.le)
            _ ≤ R⁻¹ * (S + 1) := by linarith [inv_nonneg.mpr hR_pos.le]
            _ = ε := by
              dsimp [R]
              field_simp [hε.ne', (by linarith : S + 1 ≠ 0)]
        have hmem := csInf_le hbdd ⟨α, rfl⟩
        dsimp only at hmem
        simpa using hmem.trans hsum_le

end WeightSimplex

section ScalarRoot

/-- Auxiliary product function $t \mapsto \prod_{i=1}^d (h_i - t)$ on `Fin d`. -/
def prodDiff (d : ℕ) (h : Fin d → ℝ) (t : ℝ) : ℝ :=
  ∏ i : Fin d, (h i - t)

theorem prodDiff_def (d : ℕ) (h : Fin d → ℝ) (t : ℝ) :
    prodDiff d h t = ∏ i : Fin d, (h i - t) :=
  rfl

/-- Minimum value of `h : Fin d → ℝ` for `1 ≤ d`. -/
def minFinVal (d : ℕ) (hd : 1 ≤ d) (h : Fin d → ℝ) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) h

theorem lt_minFinVal_iff {d : ℕ} (hd : 1 ≤ d) (h : Fin d → ℝ) (t : ℝ) :
    t < minFinVal d hd h ↔ ∀ i : Fin d, t < h i := by
  unfold minFinVal
  rw [Finset.lt_inf'_iff]
  exact ⟨fun h' i ↦ h' i (Finset.mem_univ i), fun h' i _ ↦ h' i⟩

theorem minFinVal_le {d : ℕ} (hd : 1 ≤ d) (h : Fin d → ℝ) (i : Fin d) :
    minFinVal d hd h ≤ h i :=
  Finset.inf'_le h (Finset.mem_univ i)

theorem exists_eq_minFinVal {d : ℕ} (hd : 1 ≤ d) (h : Fin d → ℝ) :
    ∃ i : Fin d, h i = minFinVal d hd h := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf'
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) h
  exact ⟨i, hi.symm⟩

/-- For monotone `h : Fin d → ℝ`, `minFinVal d hd h = h 0`. -/
@[simp]
theorem minFinVal_of_monotone {d : ℕ} (hd : 1 ≤ d) {h : Fin d → ℝ} (hmono : Monotone h) :
    minFinVal d hd h = h ⟨0, by omega⟩ := by
  apply le_antisymm
  · exact minFinVal_le hd h ⟨0, by omega⟩
  · refine Finset.le_inf' _ _ fun i _ ↦ ?_
    exact hmono (Fin.mk_le_mk.mpr (Nat.zero_le i.1))

private lemma fin_prod_lt_prod_of_pos {d : ℕ} (hd : 1 ≤ d) {f g : Fin d → ℝ}
    (hf : ∀ i, 0 < f i) (hfg : ∀ i, f i < g i) :
    ∏ i : Fin d, f i < ∏ i : Fin d, g i := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  induction m with
  | zero =>
    rw [Fin.prod_univ_one, Fin.prod_univ_one]
    exact hfg 0
  | succ m ih =>
    rw [Fin.prod_univ_succ]
    conv_rhs => rw [Fin.prod_univ_succ]
    have ih' := ih (by omega) (fun i ↦ hf i.succ) (fun i ↦ hfg i.succ)
    have hprod_pos : 0 < ∏ i : Fin (m + 1), f i.succ := Finset.prod_pos fun i _ ↦ hf i.succ
    exact mul_lt_mul'' (hfg 0) ih' (hf 0).le hprod_pos.le

theorem prodDiff_strictAntiOn {d : ℕ} (hd : 1 ≤ d) (h : Fin d → ℝ) :
    StrictAntiOn (prodDiff d h) (Set.Iio (minFinVal d hd h)) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have hpos₂ : ∀ i : Fin d, 0 < h i - t₂ := by
    intro i
    have := minFinVal_le hd h i
    have : t₂ < minFinVal d hd h := ht₂
    linarith
  have hlt_factor : ∀ i : Fin d, h i - t₂ < h i - t₁ := fun _ ↦ by linarith
  exact fin_prod_lt_prod_of_pos hd hpos₂ hlt_factor

theorem prodDiff_antiOn {d : ℕ} (hd : 1 ≤ d) (h : Fin d → ℝ) :
    AntitoneOn (prodDiff d h) (Set.Iic (minFinVal d hd h)) := by
  intro t₁ ht₁ t₂ ht₂ hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · have ht₁_lt : t₁ < minFinVal d hd h := lt_of_lt_of_le hlt ht₂
    rcases eq_or_lt_of_le ht₂ with rfl | ht₂_lt
    · obtain ⟨i₀, hi₀⟩ := exists_eq_minFinVal hd h
      have h0 : prodDiff d h (minFinVal d hd h) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
      rw [h0]
      exact Finset.prod_nonneg fun i _ ↦ by
        have := minFinVal_le hd h i
        linarith
    · exact ((prodDiff_strictAntiOn hd h) ht₁_lt ht₂_lt hlt).le

/-- Existence and uniqueness of the root $t < \min_i h_i$ of $\prod_{i=1}^d (h_i - t) = F$
for any $F > 0$ and $1 \le d$. -/
theorem existsUnique_prod_sub_eq (d : ℕ) (hd : 1 ≤ d) (F : ℝ) (hF : 0 < F) (h : Fin d → ℝ) :
    ∃! t : ℝ, t < minFinVal d hd h ∧ ∏ i : Fin d, (h i - t) = F := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  set m : ℝ := minFinVal d hd h
  set r : ℝ := F ^ ((1 : ℝ) / d)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hF _
  set t₀ : ℝ := m - r - 1
  have ht₀_lt : t₀ < m := by dsimp [t₀]; linarith
  have hP_t₀ : F < prodDiff d h t₀ := by
    have hfactor : ∀ i ∈ (Finset.univ : Finset (Fin d)), r + 1 ≤ h i - t₀ := by
      intro i _
      have := minFinVal_le hd h i
      dsimp [t₀, m] at *
      linarith
    have hprod_ge : (r + 1) ^ d ≤ prodDiff d h t₀ := by
      have hcard_eq : (r + 1) ^ d = ∏ _i ∈ (Finset.univ : Finset (Fin d)), (r + 1) := by
        simp
      rw [hcard_eq]
      unfold prodDiff
      induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hfactor a (Finset.mem_univ a)) ih
          (Finset.prod_nonneg fun _ _ ↦ by positivity)
          (by linarith [hfactor a (Finset.mem_univ a)])
    have hr_pow : r ^ d = F := by
      rw [← Real.rpow_natCast r d, ← Real.rpow_mul hF.le]
      simp [hd_ne]
    have hpow_lt : r ^ d < (r + 1) ^ d :=
      pow_lt_pow_left₀ (by linarith) hr_pos.le (by omega)
    linarith
  have hP_m : prodDiff d h m = 0 := by
    obtain ⟨i₀, hi₀⟩ := exists_eq_minFinVal hd h
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [m, hi₀])
  have hcont : ContinuousOn (prodDiff d h) (Set.Icc t₀ m) := by
    unfold prodDiff
    refine Continuous.continuousOn ?_
    fun_prop
  have hmem : F ∈ Set.Icc (prodDiff d h m) (prodDiff d h t₀) := by
    rw [hP_m]
    exact ⟨hF.le, hP_t₀.le⟩
  obtain ⟨t, ht_icc, ht_eq⟩ := intermediate_value_Icc' ht₀_lt.le hcont hmem
  have ht_lt : t < m := by
    refine lt_of_le_of_ne ht_icc.2 ?_
    intro htm
    rw [htm, hP_m] at ht_eq
    linarith
  refine ⟨t, ⟨ht_lt, ht_eq⟩, ?_⟩
  rintro s ⟨hs_lt, hs_eq⟩
  exact (prodDiff_strictAntiOn hd h).injOn hs_lt ht_lt (hs_eq.trans ht_eq.symm)

/-- The unique scalar root $T_F(h_1,\dots,h_d) < \min_i h_i$ satisfying
$\prod_{i=1}^d (h_i - T_F(h)) = F$ for $F > 0$ and $1 \le d$. -/
noncomputable def scalarBellmanRoot (d : ℕ) (hd : 1 ≤ d) (F : ℝ) (hF : 0 < F)
    (h : Fin d → ℝ) : ℝ :=
  Classical.choose (existsUnique_prod_sub_eq d hd F hF h).exists

theorem scalarBellmanRoot_lt_min {d : ℕ} (hd : 1 ≤ d) (F : ℝ) (hF : 0 < F) (h : Fin d → ℝ) :
    scalarBellmanRoot d hd F hF h < minFinVal d hd h :=
  (Classical.choose_spec (existsUnique_prod_sub_eq d hd F hF h).exists).1

theorem scalarBellmanRoot_lt {d : ℕ} (hd : 1 ≤ d) (F : ℝ) (hF : 0 < F) (h : Fin d → ℝ)
    (i : Fin d) :
    scalarBellmanRoot d hd F hF h < h i :=
  lt_of_lt_of_le (scalarBellmanRoot_lt_min hd F hF h) (minFinVal_le hd h i)

theorem prod_sub_scalarBellmanRoot {d : ℕ} (hd : 1 ≤ d) (F : ℝ) (hF : 0 < F) (h : Fin d → ℝ) :
    ∏ i : Fin d, (h i - scalarBellmanRoot d hd F hF h) = F :=
  (Classical.choose_spec (existsUnique_prod_sub_eq d hd F hF h).exists).2

theorem scalarBellmanRoot_eq_of_prod_eq {d : ℕ} (hd : 1 ≤ d) (F : ℝ) (hF : 0 < F)
    {h : Fin d → ℝ} {t : ℝ} (ht : t < minFinVal d hd h)
    (hprod : ∏ i : Fin d, (h i - t) = F) :
    scalarBellmanRoot d hd F hF h = t :=
  ((existsUnique_prod_sub_eq d hd F hF h).unique ⟨ht, hprod⟩
    ⟨scalarBellmanRoot_lt_min hd F hF h, prod_sub_scalarBellmanRoot hd F hF h⟩).symm

end ScalarRoot

section BellmanOperator

variable {V : Type*}

/-- The Bellman quotient $\mathcal{Q}_z(x;\alpha)$ defined in `\eqref{eq:definition-Qf}`:
$$\mathcal{Q}_z(x;\alpha) =
\frac{\sum_{i=1}^d \alpha_i H_i[z](x) - d\, f(x)^{1/d}}{\sum_{i=1}^d \alpha_i},$$
where $n = 2d$ and $fx = f(x) > 0$. -/
noncomputable def bellmanQuotient (G : SimpleGraph V)
    (d : ℕ) (x : V) [Fintype (G.neighborSet x)]
    (hdeg : (G.neighborFinset x).card = 2 * d) (fx : ℝ) (z : V → ℝ)
    (α : WeightSimplex d) : ℝ :=
  ((∑ i : Fin d, α.1 i * orderStatAvg G (i.1 + 1) (by omega) x (by omega) z) -
    (d : ℝ) * fx ^ ((1 : ℝ) / d)) / (∑ i : Fin d, α.1 i)

/-- Definitional unfolding of `bellmanQuotient`. -/
theorem bellmanQuotient_def (G : SimpleGraph V)
    (d : ℕ) (x : V) [Fintype (G.neighborSet x)]
    (hdeg : (G.neighborFinset x).card = 2 * d) (fx : ℝ) (z : V → ℝ)
    (α : WeightSimplex d) :
    bellmanQuotient G d x hdeg fx z α =
      ((∑ i : Fin d, α.1 i * orderStatAvg G (i.1 + 1) (by omega) x (by omega) z) -
        (d : ℝ) * fx ^ ((1 : ℝ) / d)) / (∑ i : Fin d, α.1 i) :=
  rfl

/-- The Bellman operator $F[z](x) = \inf_{\alpha \in \mathcal{A}_{n/2}} \mathcal{Q}_z(x;\alpha)$
defined in `\eqref{eq:definition-Ff}`. -/
noncomputable def bellmanOp (G : SimpleGraph V)
    (d : ℕ) (x : V) [Fintype (G.neighborSet x)]
    (hdeg : (G.neighborFinset x).card = 2 * d) (fx : ℝ) (z : V → ℝ) : ℝ :=
  sInf (Set.range fun α : WeightSimplex d ↦ bellmanQuotient G d x hdeg fx z α)

/-- Lower bound on `bellmanQuotient`: $\mathcal{Q}_z(x;\alpha) \ge H_1[z](x) - fx^{1/d}$
whenever $fx \ge 0$ and $1 \le d$. -/
theorem bellmanQuotient_ge_orderStatAvg_one_sub (G : SimpleGraph V)
    {d : ℕ} (hd : 1 ≤ d) (x : V) [Fintype (G.neighborSet x)]
    (hdeg : (G.neighborFinset x).card = 2 * d) {fx : ℝ} (hfx : 0 ≤ fx)
    (z : V → ℝ) (α : WeightSimplex d) :
    orderStatAvg G 1 le_rfl x (by omega) z - fx ^ ((1 : ℝ) / d) ≤
      bellmanQuotient G d x hdeg fx z α := by
  have hsum_pos : 0 < ∑ i : Fin d, α.1 i := α.sum_pos hd
  have hsum_ge : (d : ℝ) ≤ ∑ i : Fin d, α.1 i := α.sum_ge_card hd
  have hH_ge : ∑ i : Fin d, α.1 i * orderStatAvg G 1 le_rfl x (by omega) z ≤
      ∑ i : Fin d, α.1 i * orderStatAvg G (i.1 + 1) (by omega) x (by omega) z := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact mul_le_mul_of_nonneg_left
      (orderStatAvg_mono_index G le_rfl (by omega) x (by omega) z) (α.pos i).le
  have hrpow_nonneg : 0 ≤ fx ^ ((1 : ℝ) / d) := Real.rpow_nonneg hfx _
  have hnum : (orderStatAvg G 1 le_rfl x (by omega) z - fx ^ ((1 : ℝ) / d)) *
      (∑ i : Fin d, α.1 i) ≤
      (∑ i : Fin d, α.1 i * orderStatAvg G (i.1 + 1) (by omega) x (by omega) z) -
        (d : ℝ) * fx ^ ((1 : ℝ) / d) := by
    have h1 : (d : ℝ) * fx ^ ((1 : ℝ) / d) ≤ fx ^ ((1 : ℝ) / d) * ∑ i : Fin d, α.1 i := by
      nlinarith
    rw [← Finset.sum_mul] at hH_ge
    nlinarith
  rw [bellmanQuotient_def, le_div_iff₀ hsum_pos]
  linarith

/-- Lower bound on `bellmanOp` (Remark 3.8): $H_1[z](x) - fx^{1/d} \le F[z](x)$. -/
theorem bellmanOp_ge_orderStatAvg_one_sub (G : SimpleGraph V)
    {d : ℕ} (hd : 1 ≤ d) (x : V) [Fintype (G.neighborSet x)]
    (hdeg : (G.neighborFinset x).card = 2 * d) {fx : ℝ} (hfx : 0 ≤ fx) (z : V → ℝ) :
    orderStatAvg G 1 le_rfl x (by omega) z - fx ^ ((1 : ℝ) / d) ≤
      bellmanOp G d x hdeg fx z := by
  refine le_csInf ⟨_, ⟨WeightSimplex.one d, rfl⟩⟩ ?_
  rintro _ ⟨α, rfl⟩
  exact bellmanQuotient_ge_orderStatAvg_one_sub G hd x hdeg hfx z α

/-- Boundedness below of the range defining `bellmanOp`. -/
theorem bddBelow_range_bellmanQuotient (G : SimpleGraph V)
    {d : ℕ} (hd : 1 ≤ d) (x : V) [Fintype (G.neighborSet x)]
    (hdeg : (G.neighborFinset x).card = 2 * d) {fx : ℝ} (hfx : 0 ≤ fx) (z : V → ℝ) :
    BddBelow (Set.range fun α : WeightSimplex d ↦ bellmanQuotient G d x hdeg fx z α) :=
  ⟨orderStatAvg G 1 le_rfl x (by omega) z - fx ^ ((1 : ℝ) / d), by
    rintro _ ⟨α, rfl⟩
    exact bellmanQuotient_ge_orderStatAvg_one_sub G hd x hdeg hfx z α⟩

/-- Upper bound on `bellmanOp` (Remark 3.8): $F[z](x) \le H_d[z](x)$ for $fx \ge 0$. -/
theorem bellmanOp_le_orderStatAvg_top (G : SimpleGraph V)
    {d : ℕ} (hd : 1 ≤ d) (x : V) [Fintype (G.neighborSet x)]
    (hdeg : (G.neighborFinset x).card = 2 * d) {fx : ℝ} (hfx : 0 ≤ fx) (z : V → ℝ) :
    bellmanOp G d x hdeg fx z ≤ orderStatAvg G d hd x (by omega) z := by
  have hbdd := bddBelow_range_bellmanQuotient G hd x hdeg hfx z
  have hle : bellmanOp G d x hdeg fx z ≤ bellmanQuotient G d x hdeg fx z (WeightSimplex.one d) :=
    csInf_le hbdd ⟨WeightSimplex.one d, rfl⟩
  refine hle.trans ?_
  rw [bellmanQuotient_def]
  have hsum1 : ∑ _i : Fin d, (WeightSimplex.one d).1 _i = (d : ℝ) := by simp [WeightSimplex.one]
  rw [hsum1]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  rw [div_le_iff₀ hd_pos]
  have hrpow_nonneg : 0 ≤ fx ^ ((1 : ℝ) / d) := Real.rpow_nonneg hfx _
  have hsum_le : ∑ i : Fin d, (WeightSimplex.one d).1 i *
      orderStatAvg G (i.1 + 1) (by omega) x (by omega) z ≤
      (d : ℝ) * orderStatAvg G d hd x (by omega) z := by
    calc
      ∑ i : Fin d, (WeightSimplex.one d).1 i *
          orderStatAvg G (i.1 + 1) (by omega) x (by omega) z
          ≤ ∑ _i : Fin d, orderStatAvg G d hd x (by omega) z := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        simp only [WeightSimplex.one, one_mul]
        exact orderStatAvg_mono_index G (by omega) (by omega) x (by omega) z
      _ = (d : ℝ) * orderStatAvg G d hd x (by omega) z := by simp
  nlinarith

/-- Monotonicity of `bellmanOp` with respect to pointwise inequalities on neighbors. -/
theorem bellmanOp_mono (G : SimpleGraph V)
    {d : ℕ} (hd : 1 ≤ d) (x : V) [Fintype (G.neighborSet x)]
    (hdeg : (G.neighborFinset x).card = 2 * d) {fx : ℝ} (hfx : 0 ≤ fx)
    {u v : V → ℝ} (huv : ∀ y ∈ G.neighborFinset x, u y ≤ v y) :
    bellmanOp G d x hdeg fx u ≤ bellmanOp G d x hdeg fx v := by
  refine le_csInf ⟨_, ⟨WeightSimplex.one d, rfl⟩⟩ ?_
  rintro _ ⟨α, rfl⟩
  dsimp only
  have hbdd := bddBelow_range_bellmanQuotient G hd x hdeg hfx u
  have hle := csInf_le hbdd ⟨α, rfl⟩
  dsimp only at hle
  refine hle.trans ?_
  rw [bellmanQuotient_def, bellmanQuotient_def]
  refine div_le_div_of_nonneg_right ?_ (α.sum_pos hd).le
  refine sub_le_sub_right ?_ _
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact mul_le_mul_of_nonneg_left
    (orderStatAvg_mono G (by omega) x (by omega) huv) (α.pos i).le

/-- Translation equivariance of `bellmanOp`: $F[z + c](x) = F[z](x) + c$. -/
@[simp]
theorem bellmanOp_add_const (G : SimpleGraph V)
    {d : ℕ} (hd : 1 ≤ d) (x : V) [Fintype (G.neighborSet x)]
    (hdeg : (G.neighborFinset x).card = 2 * d) {fx : ℝ} (hfx : 0 ≤ fx)
    (z : V → ℝ) (c : ℝ) :
    bellmanOp G d x hdeg fx (fun y ↦ z y + c) = bellmanOp G d x hdeg fx z + c := by
  have hquot : ∀ α : WeightSimplex d,
      bellmanQuotient G d x hdeg fx (fun y ↦ z y + c) α =
        bellmanQuotient G d x hdeg fx z α + c := by
    intro α
    have hsum_ne : (∑ i : Fin d, α.1 i) ≠ 0 := (α.sum_pos hd).ne'
    simp only [bellmanQuotient_def, orderStatAvg_add_const, mul_add, Finset.sum_add_distrib,
      ← Finset.sum_mul]
    field_simp [hsum_ne]
    ring
  apply le_antisymm
  · have hbdd := bddBelow_range_bellmanQuotient G hd x hdeg hfx (fun y ↦ z y + c)
    rw [← sub_le_iff_le_add]
    refine le_csInf ⟨_, ⟨WeightSimplex.one d, rfl⟩⟩ ?_
    rintro _ ⟨α, rfl⟩
    dsimp only
    rw [sub_le_iff_le_add, ← hquot α]
    exact csInf_le hbdd ⟨α, rfl⟩
  · have hbdd := bddBelow_range_bellmanQuotient G hd x hdeg hfx z
    refine le_csInf ⟨_, ⟨WeightSimplex.one d, rfl⟩⟩ ?_
    rintro _ ⟨α, rfl⟩
    dsimp only
    rw [hquot α]
    exact add_le_add_left (csInf_le hbdd ⟨α, rfl⟩) c

/-- Proposition 3.1: for $u$ strictly graph-convex on $A$,
$x \in A$, and $\theta > \frac{\mathcal{L}[u](x)}{\frac{2}{n}\lambda_1[u](x)}$, the infimum of
$\frac{2}{n}\sum_{i=1}^{n/2} \alpha_i \lambda_i[u](x)$ over $\mathcal{A}_{n/2}$ equals the
infimum over $\mathcal{A}_{n/2}(\theta)$, and is attained at some
$\alpha^* \in \mathcal{A}_{n/2}(\theta)$ satisfying
$\mathcal{M}[u](x) = \left(\frac{2}{n}\sum_{i=1}^{n/2} \alpha^*_i \lambda_i[u](x)\right)^{n/2}$. -/
theorem inf_weighted_eigenvalue_eq_bounded (G : SimpleGraph V)
    [∀ y, Fintype (G.neighborSet y)] {A : Set V} {d : ℕ} (hd : 1 ≤ d)
    (hdeg : ∀ y ∈ A, (G.neighborFinset y).card = 2 * d)
    {u : V → ℝ} (hconv : IsStrictlyGraphConvexOn G A u) {x : V} (hx : x ∈ A)
    {θ : ℝ}
    (hθ : graphLaplacian G u x /
      ((2 / ((G.neighborFinset x).card : ℝ)) *
        discreteEigenvalue G 1 le_rfl x (by have := hdeg x hx; omega) u) < θ) :
    (sInf (Set.range fun α : WeightSimplex d ↦
        (2 / ((G.neighborFinset x).card : ℝ)) *
          ∑ i : Fin d, α.1 i *
            discreteEigenvalue G (i.1 + 1) (by omega) x (by have := hdeg x hx; omega) u) =
      sInf (Set.range fun α : BoundedWeightSimplex d θ ↦
        (2 / ((G.neighborFinset x).card : ℝ)) *
          ∑ i : Fin d, α.1.1 i *
            discreteEigenvalue G (i.1 + 1) (by omega) x (by have := hdeg x hx; omega) u)) ∧
    ∃ αStar : BoundedWeightSimplex d θ,
      graphMongeAmpere G d x (hdeg x hx) u =
        ((2 / ((G.neighborFinset x).card : ℝ)) *
          ∑ i : Fin d, αStar.1.1 i *
            discreteEigenvalue G (i.1 + 1) (by omega) x
              (by have := hdeg x hx; omega) u) ^ d := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  have hcard : ((G.neighborFinset x).card : ℝ) = 2 * d := by
    rw [hdeg x hx]; push_cast; rfl
  have htwo_div : (2 / ((G.neighborFinset x).card : ℝ)) = 1 / d := by
    rw [hcard]; field_simp [hd_ne]
  have hlam_pos : ∀ i : Fin d,
      0 < discreteEigenvalue G (i.1 + 1) (by omega) x (by have := hdeg x hx; omega) u :=
    (isStrictlyGraphConvexOn_iff_forall_discreteEigenvalue_pos G A hd hdeg u).mp hconv x hx
  have hlam1_pos :
      0 < discreteEigenvalue G 1 le_rfl x (by have := hdeg x hx; omega) u := by
    simpa using hlam_pos ⟨0, by omega⟩
  have hlap := graphLaplacian_eq_two_div_card_sum_discreteEigenvalue G hd x (hdeg x hx) u
  obtain ⟨α₀, hα₀_coord, hα₀_sum⟩ := exists_weightSimplex_sum_eq_geomMean_mul hd hlam_pos
  have hM_pos : 0 < graphMongeAmpere G d x (hdeg x hx) u :=
    Finset.prod_pos fun i _ ↦ hlam_pos i
  have hgm_le_lap : (graphMongeAmpere G d x (hdeg x hx) u) ^ ((1 : ℝ) / d) ≤
      graphLaplacian G u x := by
    have hgm := geomMean_mul_le_sum_weightSimplex hd (fun i ↦ (hlam_pos i).le) (WeightSimplex.one d)
    rw [hlap, htwo_div]
    simp only [WeightSimplex.one, one_mul] at hgm
    rw [graphMongeAmpere_def G d x (hdeg x hx) u, one_div, inv_mul_eq_div, le_div_iff₀ hd_pos]
    simpa [one_div, mul_comm] using hgm
  have hlap_nonneg : 0 ≤ graphLaplacian G u x :=
    (Real.rpow_nonneg hM_pos.le _).trans hgm_le_lap
  have hα₀_bdd : ∀ i : Fin d, α₀.1 i ≤ θ := by
    intro i
    rw [hα₀_coord i, ← graphMongeAmpere_def G d x (hdeg x hx) u]
    have hlam_ge : discreteEigenvalue G 1 le_rfl x (by have := hdeg x hx; omega) u ≤
        discreteEigenvalue G (i.1 + 1) (by omega) x (by have := hdeg x hx; omega) u :=
      discreteEigenvalue_mono_index G le_rfl (by omega) x (by have := hdeg x hx; omega) u
    have hdiv_le : (graphMongeAmpere G d x (hdeg x hx) u) ^ ((1 : ℝ) / d) /
        discreteEigenvalue G (i.1 + 1) (by omega) x (by have := hdeg x hx; omega) u ≤
        graphLaplacian G u x /
          discreteEigenvalue G 1 le_rfl x (by have := hdeg x hx; omega) u :=
      div_le_div₀ hlap_nonneg hgm_le_lap hlam1_pos hlam_ge
    have hfactor_le : (2 / ((G.neighborFinset x).card : ℝ)) ≤ 1 := by
      rw [htwo_div, div_le_one hd_pos]
      exact Nat.one_le_cast.mpr hd
    have hstep : graphLaplacian G u x /
        discreteEigenvalue G 1 le_rfl x (by have := hdeg x hx; omega) u ≤
        graphLaplacian G u x /
          ((2 / ((G.neighborFinset x).card : ℝ)) *
            discreteEigenvalue G 1 le_rfl x (by have := hdeg x hx; omega) u) := by
      refine div_le_div_of_nonneg_left hlap_nonneg
        (mul_pos (by rw [htwo_div]; positivity) hlam1_pos) ?_
      nlinarith
    exact (lt_of_le_of_lt (hdiv_le.trans hstep) hθ).le
  let αStar : BoundedWeightSimplex d θ := ⟨α₀, hα₀_bdd⟩
  have hval : (2 / ((G.neighborFinset x).card : ℝ)) *
      ∑ i : Fin d, αStar.1.1 i *
        discreteEigenvalue G (i.1 + 1) (by omega) x (by have := hdeg x hx; omega) u =
      (graphMongeAmpere G d x (hdeg x hx) u) ^ ((1 : ℝ) / d) := by
    rw [htwo_div, hα₀_sum, ← graphMongeAmpere_def G d x (hdeg x hx) u, one_div,
      inv_mul_cancel_left₀ hd_ne]
  have hlow : ∀ α : WeightSimplex d,
      (graphMongeAmpere G d x (hdeg x hx) u) ^ ((1 : ℝ) / d) ≤
        (2 / ((G.neighborFinset x).card : ℝ)) *
          ∑ i : Fin d, α.1 i *
            discreteEigenvalue G (i.1 + 1) (by omega) x (by have := hdeg x hx; omega) u := by
    intro α
    rw [htwo_div, graphMongeAmpere_def G d x (hdeg x hx) u]
    have hgm := geomMean_mul_le_sum_weightSimplex hd (fun i ↦ (hlam_pos i).le) α
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hd_pos]
    simpa [one_div, mul_comm] using hgm
  have hbdd_full : BddBelow (Set.range fun α : WeightSimplex d ↦
      (2 / ((G.neighborFinset x).card : ℝ)) *
        ∑ i : Fin d, α.1 i *
          discreteEigenvalue G (i.1 + 1) (by omega) x (by have := hdeg x hx; omega) u) := by
    refine ⟨(graphMongeAmpere G d x (hdeg x hx) u) ^ ((1 : ℝ) / d), ?_⟩
    rintro _ ⟨α, rfl⟩
    exact hlow α
  have hbdd_sub : BddBelow (Set.range fun α : BoundedWeightSimplex d θ ↦
      (2 / ((G.neighborFinset x).card : ℝ)) *
        ∑ i : Fin d, α.1.1 i *
          discreteEigenvalue G (i.1 + 1) (by omega) x (by have := hdeg x hx; omega) u) := by
    refine ⟨(graphMongeAmpere G d x (hdeg x hx) u) ^ ((1 : ℝ) / d), ?_⟩
    rintro _ ⟨α, rfl⟩
    exact hlow α.1
  refine ⟨?_, αStar, ?_⟩
  · apply le_antisymm
    · refine le_csInf ⟨_, ⟨αStar, rfl⟩⟩ ?_
      rintro _ ⟨α, rfl⟩
      exact csInf_le hbdd_full ⟨α.1, rfl⟩
    · refine le_csInf ⟨_, ⟨WeightSimplex.one d, rfl⟩⟩ ?_
      rintro _ ⟨α, rfl⟩
      have hinf_le : sInf (Set.range fun β : BoundedWeightSimplex d θ ↦
          (2 / ((G.neighborFinset x).card : ℝ)) *
            ∑ i : Fin d, β.1.1 i *
              discreteEigenvalue G (i.1 + 1) (by omega) x (by have := hdeg x hx; omega) u) ≤
          (graphMongeAmpere G d x (hdeg x hx) u) ^ ((1 : ℝ) / d) :=
        (csInf_le hbdd_sub ⟨αStar, rfl⟩).trans hval.le
      exact hinf_le.trans (hlow α)
  · rw [hval, ← Real.rpow_natCast _ d, ← Real.rpow_mul hM_pos.le]
    simp [hd_ne]

/-- Exact characterization: for $fx > 0$, the Bellman operator $F[z](x)$ equals the unique
scalar root $T_{fx}(H_1[z](x), \dots, H_d[z](x))$ and is attained at an explicit weight
$\alpha^* \in \mathcal{A}_d$. -/
theorem bellmanOp_eq_scalarBellmanRoot_and_exists_attainer (G : SimpleGraph V)
    {d : ℕ} (hd : 1 ≤ d) (x : V) [Fintype (G.neighborSet x)]
    (hdeg : (G.neighborFinset x).card = 2 * d) {fx : ℝ} (hfx : 0 < fx) (z : V → ℝ) :
    bellmanOp G d x hdeg fx z =
      scalarBellmanRoot d hd fx hfx
        (fun i : Fin d ↦ orderStatAvg G (i.1 + 1) (by omega) x (by omega) z) ∧
    ∃ αStar : WeightSimplex d,
      bellmanOp G d x hdeg fx z = bellmanQuotient G d x hdeg fx z αStar := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  let h : Fin d → ℝ := fun i ↦ orderStatAvg G (i.1 + 1) (by omega) x (by omega) z
  set tStar : ℝ := scalarBellmanRoot d hd fx hfx h
  have htStar_lt : ∀ i : Fin d, tStar < h i := scalarBellmanRoot_lt hd fx hfx h
  have htStar_prod : ∏ i : Fin d, (h i - tStar) = fx := prod_sub_scalarBellmanRoot hd fx hfx h
  have hrpow : (∏ i : Fin d, (h i - tStar)) ^ ((1 : ℝ) / d) = fx ^ ((1 : ℝ) / d) := by
    rw [htStar_prod]
  obtain ⟨αStar, _, hαStar_sum⟩ :=
    exists_weightSimplex_sum_eq_geomMean_mul hd (fun i ↦ sub_pos.mpr (htStar_lt i))
  rw [hrpow] at hαStar_sum
  have hquot_star : bellmanQuotient G d x hdeg fx z αStar = tStar := by
    rw [bellmanQuotient_def]
    have hsum_pos : 0 < ∑ i : Fin d, αStar.1 i := αStar.sum_pos hd
    have hnum : (∑ i : Fin d, αStar.1 i * h i) - (d : ℝ) * fx ^ ((1 : ℝ) / d) =
        tStar * ∑ i : Fin d, αStar.1 i := by
      have hdecomp : ∑ i : Fin d, αStar.1 i * (h i - tStar) =
          (∑ i : Fin d, αStar.1 i * h i) - tStar * ∑ i : Fin d, αStar.1 i := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
        ring
      linarith
    have hval : ((∑ i : Fin d, αStar.1 i * h i) - (d : ℝ) * fx ^ ((1 : ℝ) / d)) /
        (∑ i : Fin d, αStar.1 i) = tStar := by
      rw [hnum, mul_div_cancel_right₀ tStar hsum_pos.ne']
    exact hval
  have hge : ∀ α : WeightSimplex d, tStar ≤ bellmanQuotient G d x hdeg fx z α := by
    intro α
    rw [bellmanQuotient_def, le_div_iff₀ (α.sum_pos hd)]
    have hgm := geomMean_mul_le_sum_weightSimplex hd (fun i ↦ (sub_pos.mpr (htStar_lt i)).le) α
    rw [hrpow] at hgm
    have hdecomp : ∑ i : Fin d, α.1 i * (h i - tStar) =
        (∑ i : Fin d, α.1 i * h i) - tStar * ∑ i : Fin d, α.1 i := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      ring
    linarith
  have hbdd := bddBelow_range_bellmanQuotient G hd x hdeg hfx.le z
  have hbell_eq : bellmanOp G d x hdeg fx z = tStar := by
    apply le_antisymm
    · exact hquot_star ▸ csInf_le hbdd ⟨αStar, rfl⟩
    · refine le_csInf ⟨_, ⟨WeightSimplex.one d, rfl⟩⟩ ?_
      rintro _ ⟨α, rfl⟩
      exact hge α
  exact ⟨hbell_eq, αStar, hbell_eq.trans hquot_star.symm⟩

/-- Lemma 3.2: for every
$x \in \mathcal{X} \setminus \mathcal{O}$ and $f(x) > 0$, there exists
$\alpha^* \in \mathcal{A}_{n/2}$ such that $F[u](x) = \mathcal{Q}_u(x; \alpha^*)$. -/
theorem exists_weightSimplex_bellmanOp_eq (G : SimpleGraph V)
    {d : ℕ} (hd : 1 ≤ d) (x : V) [Fintype (G.neighborSet x)]
    (hdeg : (G.neighborFinset x).card = 2 * d) {fx : ℝ} (hfx : 0 < fx) (u : V → ℝ) :
    ∃ αStar : WeightSimplex d,
      bellmanOp G d x hdeg fx u = bellmanQuotient G d x hdeg fx u αStar :=
  (bellmanOp_eq_scalarBellmanRoot_and_exists_attainer G hd x hdeg hfx u).2

/-- Identity `bellmanOp = scalarBellmanRoot`. -/
theorem bellmanOp_eq_scalarBellmanRoot (G : SimpleGraph V)
    {d : ℕ} (hd : 1 ≤ d) (x : V) [Fintype (G.neighborSet x)]
    (hdeg : (G.neighborFinset x).card = 2 * d) {fx : ℝ} (hfx : 0 < fx) (z : V → ℝ) :
    bellmanOp G d x hdeg fx z =
      scalarBellmanRoot d hd fx hfx
        (fun i : Fin d ↦ orderStatAvg G (i.1 + 1) (by omega) x (by omega) z) :=
  (bellmanOp_eq_scalarBellmanRoot_and_exists_attainer G hd x hdeg hfx z).1

/-- Theorem 3.3 (`\label{theorem:equivalent-formulation}`, `\eqref{eq:closed-form-MA}`):
for $f : \mathcal{X} \setminus \mathcal{O} \to (0, \infty)$, a function
$u : \mathcal{X} \to \mathbb{R}$ satisfies the Bellman fixed-point equation $u(x) = F[u](x)$
for all $x \in \mathcal{X} \setminus \mathcal{O}$ if and only if $u$ is strictly graph-convex
on $\mathcal{X} \setminus \mathcal{O}$ and satisfies $\mathcal{M}[u](x) = f(x)$ for all
$x \in \mathcal{X} \setminus \mathcal{O}$. -/
theorem bellmanOp_fixed_iff_isStrictlyGraphConvexOn_and_graphMongeAmpere_eq
    (G : SimpleGraph V) [∀ y, Fintype (G.neighborSet y)] (O : Set V)
    {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ x ∉ O, (G.neighborFinset x).card = 2 * d)
    (f : V → ℝ) (hf : ∀ x ∉ O, 0 < f x) (u : V → ℝ) :
    (∀ x (hx : x ∉ O), u x = bellmanOp G d x (hdeg x hx) (f x) u) ↔
      IsStrictlyGraphConvexOn G Oᶜ u ∧
      ∀ x (hx : x ∉ O), graphMongeAmpere G d x (hdeg x hx) u = f x := by
  have h2 : ∀ x ∈ Oᶜ, 2 ≤ (G.neighborFinset x).card := fun x hx ↦ by
    have := hdeg x hx; omega
  constructor
  · intro hfixed
    have hpos_all : ∀ x (hx : x ∉ O) (i : Fin d),
        0 < discreteEigenvalue G (i.1 + 1) (by omega) x
          (by have := hdeg x hx; omega) u := by
      intro x hx i
      rw [discreteEigenvalue_eq_sub, hfixed x hx,
        bellmanOp_eq_scalarBellmanRoot G hd x (hdeg x hx) (hf x hx) u]
      exact sub_pos.mpr (scalarBellmanRoot_lt hd (f x) (hf x hx) _ i)
    refine ⟨?_, ?_⟩
    · exact (isStrictlyGraphConvexOn_iff_forall_discreteEigenvalue_pos G Oᶜ hd hdeg u).mpr
        fun x hx i ↦ hpos_all x hx i
    · intro x hx
      rw [graphMongeAmpere_def]
      have heq_sub : ∀ i : Fin d,
          discreteEigenvalue G (i.1 + 1) (by omega) x (by have := hdeg x hx; omega) u =
            orderStatAvg G (i.1 + 1) (by omega) x (by have := hdeg x hx; omega) u -
              scalarBellmanRoot d hd (f x) (hf x hx)
                (fun j : Fin d ↦ orderStatAvg G (j.1 + 1) (by omega) x
                  (by have := hdeg x hx; omega) u) := by
        intro i
        rw [discreteEigenvalue_eq_sub, hfixed x hx,
          bellmanOp_eq_scalarBellmanRoot G hd x (hdeg x hx) (hf x hx) u]
      simp_rw [heq_sub]
      exact prod_sub_scalarBellmanRoot hd (f x) (hf x hx) _
  · rintro ⟨hconv, hma⟩ x hx
    rw [bellmanOp_eq_scalarBellmanRoot G hd x (hdeg x hx) (hf x hx) u]
    symm
    refine scalarBellmanRoot_eq_of_prod_eq hd (f x) (hf x hx) ?_ ?_
    · refine (Finset.lt_inf'_iff _).mpr fun i _ ↦ ?_
      have hpos := (isStrictlyGraphConvexOn_iff_forall_discreteEigenvalue_pos G Oᶜ hd hdeg u).mp
        hconv x hx i
      rw [discreteEigenvalue_eq_sub] at hpos
      linarith
    · have hprod := hma x hx
      rw [graphMongeAmpere_def] at hprod
      simpa only [discreteEigenvalue_eq_sub] using hprod

end BellmanOperator

end Papers.arxiv_2608_22580
