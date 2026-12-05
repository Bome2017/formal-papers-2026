module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vu Trung Hieu, "A connectedness result for
   convex polynomial multi-objective optimization without boundedness", arXiv:2610.01029,
   https://arxiv.org/abs/2610.01029. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.LocalCriticality
public import Papers.arxiv_2610_01029.Defs
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic

import PaperLib.Analysis.AnalyticOMinimality.CellDecomposition
import PaperLib.Analysis.AnalyticOMinimality.CellGeometry
import PaperLib.Analysis.AnalyticOMinimality.DefinableCalculus
import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.Semialgebraic
import TauCeti.Geometry.RealAlgebraic.CAD.Existence
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.QuantifierElimination

/-!
# Semialgebraicity and Path-Connectedness of Weak Pareto Solution Sets

This module formalizes Section 4.2 (`\label{subs:path}`) of `arXiv:2610.01029`:

- **Projection closure for finite parameter blocks** (`isSemialgebraic_setOf_exists_sum`):
  iterating `TauCeti.IsSemialgebraic.image_comp_some` via `TauCeti.HasSemialgebraicProjections ℝ`
  shows that existential quantification over `Fin k → ℝ` preserves `TauCeti.IsSemialgebraic`.
- **Semialgebraicity of weak Pareto solution sets** (`isSemialgebraic_weakParetoSet`):
  for polynomial objectives `f_1, …, f_m` and polynomial constraints `g_1, …, g_s`, the weak
  Pareto solution set
  `Multiobjective.weakParetoSet (polyConstraintSet g) (fun x i ↦ polyEval (f i) x)`
  is `TauCeti.IsSemialgebraic`.
- **Semialgebraic Curve Selection** (`exists_continuous_curve_of_mem_closure`) and
  **path-connectedness of connected semialgebraic sets**
  (`isPathConnected_of_isConnected_of_isSemialgebraic`): using definable Skolem choice
  (`Real.OMinimalStructure.exists_definableMap_skolem`) and `C⁰` cell decomposition
  (`Real.OMinimalStructure.exists_cellPartition_zero`,
  `Real.OMinimalStructure.exists_cellPartition_continuous_fin`,
  `Real.OMinimalStructure.IsSmoothCell.isPathConnected`) in `Real.semialgebraicOMinimalStructure`.

## Main declarations

- `Papers.«arxiv-2610.01029».isSemialgebraic_setOf_exists_sum`
- `Papers.«arxiv-2610.01029».isSemialgebraic_weakParetoSet`
- `Papers.«arxiv-2610.01029».exists_continuous_curve_of_mem_closure`
- `Papers.«arxiv-2610.01029».isPathConnected_of_isConnected_of_isSemialgebraic`

## Source correspondence

- Section 4.2 (`connected.tex:565-578`, `\label{subs:path}`):
  `isSemialgebraic_weakParetoSet` and `isPathConnected_of_isConnected_of_isSemialgebraic`.
-/

@[expose] public section

namespace Papers.arxiv_2610_01029

open Set Filter Topology MvPolynomial TauCeti

/-! ### Projection Closure and Semialgebraicity of Weak Pareto Sets -/

section SemialgebraicWeakPareto

/-- Existential quantification over `Fin k → ℝ` preserves `TauCeti.IsSemialgebraic` on `σ → ℝ`. -/
theorem isSemialgebraic_setOf_exists_sum {σ : Type*} :
    ∀ {k : ℕ} {S : Set (σ ⊕ Fin k → ℝ)}, TauCeti.IsSemialgebraic S →
      TauCeti.IsSemialgebraic {x : σ → ℝ | ∃ y : Fin k → ℝ, Sum.elim x y ∈ S}
  | 0, S, hS => by
    have heq : {x : σ → ℝ | ∃ y : Fin 0 → ℝ, Sum.elim x y ∈ S} =
        (fun x : σ → ℝ ↦ Sum.elim x Fin.elim0) ⁻¹' S := by
      ext x
      simp only [mem_ofPred_eq, mem_preimage]
      exact ⟨fun ⟨y, hy⟩ ↦ Subsingleton.elim y Fin.elim0 ▸ hy, fun hx ↦ ⟨Fin.elim0, hx⟩⟩
    rw [heq]
    have hcomp :
        (fun x : σ → ℝ ↦ Sum.elim x Fin.elim0) = fun x ↦ x ∘ Sum.elim id finZeroElim := by
      ext x (a | i)
      · rfl
      · exact Fin.elim0 i
    rw [hcomp]
    exact hS.preimage_comp (Sum.elim id finZeroElim)
  | k + 1, S, hS => by
    let g : σ ⊕ Fin (k + 1) → Option (σ ⊕ Fin k) :=
      Sum.elim (some ∘ Sum.inl) (Fin.snoc (some ∘ Sum.inr) none)
    have hg (z : Option (σ ⊕ Fin k) → ℝ) :
        z ∘ g = Sum.elim (z ∘ some ∘ Sum.inl) (Fin.snoc (z ∘ some ∘ Sum.inr) (z none)) := by
      ext (a | i)
      · simp [g]
      · refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [g]
    have hstep : TauCeti.IsSemialgebraic
        {w : σ ⊕ Fin k → ℝ | ∃ a : ℝ, Sum.elim (w ∘ Sum.inl) (Fin.snoc (w ∘ Sum.inr) a) ∈ S} := by
      convert ((hS.preimage_comp g).image_comp_some) using 1
      ext w
      simp only [mem_ofPred_eq, mem_image, mem_preimage, hg]
      constructor
      · rintro ⟨a, ha⟩
        exact ⟨fun o ↦ o.elim a w, ha, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z none, hz⟩
    have ih := isSemialgebraic_setOf_exists_sum (k := k) hstep
    convert ih using 1
    ext x
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨Fin.init y, y (Fin.last k), ?_⟩
      have hsum :
          Sum.elim (Sum.elim x (Fin.init y) ∘ Sum.inl)
            (Fin.snoc (Sum.elim x (Fin.init y) ∘ Sum.inr) (y (Fin.last k))) = Sum.elim x y := by
        ext (a | i)
        · rfl
        · refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
      rwa [hsum]
    · rintro ⟨y₀, a, hya⟩
      exact ⟨Fin.snoc y₀ a, hya⟩

/-- **Semialgebraicity of `Sol^w(K, f)` (`\label{subs:path}`)**: For polynomial objectives
`f_1, …, f_m` and polynomial constraints `g_1, …, g_s`, the weak Pareto solution set
`Multiobjective.weakParetoSet (polyConstraintSet g) (fun x i ↦ polyEval (f i) x)` is
semialgebraic (`TauCeti.IsSemialgebraic`). -/
theorem isSemialgebraic_weakParetoSet {n m s : ℕ}
    (f : Fin m → MvPolynomial (Fin n) ℝ) (g : Fin s → MvPolynomial (Fin n) ℝ) :
    TauCeti.IsSemialgebraic
      (Multiobjective.weakParetoSet (polyConstraintSet g) (fun x i ↦ polyEval (f i) x)) := by
  have hK : TauCeti.IsSemialgebraic (polyConstraintSet g) := by
    have heq : polyConstraintSet g = ⋂ j : Fin s, {x : Fin n → ℝ | eval x (g j) ≤ 0} := by
      ext x; simp [polyEval_def]
    rw [heq]
    exact TauCeti.IsSemialgebraic.iInter fun j ↦ TauCeti.isSemialgebraic_eval_le (g j) 0
  let E : Set (Fin n ⊕ Fin n → ℝ) :=
    (⋂ j : Fin s, {z : Fin n ⊕ Fin n → ℝ | eval z (rename Sum.inr (g j)) ≤ 0}) ∩
    (⋂ i : Fin m, {z : Fin n ⊕ Fin n → ℝ |
      eval z (rename Sum.inr (f i)) < eval z (rename Sum.inl (f i))})
  have hE : TauCeti.IsSemialgebraic E :=
    (TauCeti.IsSemialgebraic.iInter fun j ↦
      TauCeti.isSemialgebraic_eval_le (rename Sum.inr (g j)) 0).inter
    (TauCeti.IsSemialgebraic.iInter fun i ↦
      TauCeti.isSemialgebraic_eval_lt (rename Sum.inr (f i)) (rename Sum.inl (f i)))
  have hB : TauCeti.IsSemialgebraic {x : Fin n → ℝ | ∃ y : Fin n → ℝ, Sum.elim x y ∈ E} :=
    isSemialgebraic_setOf_exists_sum hE
  have heq_set :
      Multiobjective.weakParetoSet (polyConstraintSet g) (fun x i ↦ polyEval (f i) x) =
        polyConstraintSet g \ {x : Fin n → ℝ | ∃ y : Fin n → ℝ, Sum.elim x y ∈ E} := by
    ext x
    simp only [Multiobjective.weakParetoSet_def, Multiobjective.isWeaklyEfficient_iff,
      Multiobjective.stronglyDominates_iff, mem_ofPred_eq, Set.mem_sdiff, E, mem_inter_iff,
      mem_iInter, eval_rename, Sum.elim_comp_inr, Sum.elim_comp_inl, mem_polyConstraintSet_iff,
      polyEval_def, not_exists, not_and, not_forall]
  rw [heq_set]
  exact hK.sdiff hB

end SemialgebraicWeakPareto

/-! ### Semialgebraic Curve Selection and Path-Connectedness -/

section CurveSelectionAndPathConnected

/-- Every nonempty connected subset of `Fin 1 → ℝ` is preconnected along coordinate `0`, so if it
contains points arbitrarily close to `0` in `(0, ∞)`, it contains `(0, δ]` for some `δ > 0`. -/
private lemma exists_Ioc_subset_of_isConnected_fin_one {C : Set (Fin 1 → ℝ)}
    (hC : IsConnected C)
    (hnear : ∀ δ : ℝ, 0 < δ → ∃ t ∈ Set.Ioo (0 : ℝ) δ, (fun _ : Fin 1 ↦ t) ∈ C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ioc (0 : ℝ) δ, (fun _ : Fin 1 ↦ t) ∈ C := by
  let e : ℝ ≃ₜ (Fin 1 → ℝ) := (Homeomorph.funUnique (Fin 1) ℝ).symm
  let I : Set ℝ := e ⁻¹' C
  have hI_conn : IsConnected I := e.isConnected_preimage.mpr hC
  have hI_ord : I.OrdConnected := IsPreconnected.ordConnected hI_conn.isPreconnected
  obtain ⟨t₁, ht₁_mem, ht₁C⟩ := hnear 1 zero_lt_one
  have ht₁I : t₁ ∈ I := ht₁C
  refine ⟨t₁, ht₁_mem.1, fun t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
  · exact ht₁C
  · obtain ⟨t₀, ht₀_mem, ht₀C⟩ := hnear t ht.1
    have ht₀I : t₀ ∈ I := ht₀C
    exact hI_ord.out ht₀I ht₁I ⟨ht₀_mem.2.le, ht.2⟩

/-- **Semialgebraic Curve Selection**: For any semialgebraic set `X ⊆ Fin n → ℝ` and any point
`p ∈ closure X`, there exists a continuous curve `γ : ℝ → Fin n → ℝ` on `[0, 1]` with `γ 0 = p`
and `γ r ∈ X` for all `r ∈ (0, 1]`. -/
theorem exists_continuous_curve_of_mem_closure {n : ℕ} {X : Set (Fin n → ℝ)}
    (hX : TauCeti.IsSemialgebraic X) {p : Fin n → ℝ} (hp : p ∈ closure X) :
    ∃ γ : ℝ → Fin n → ℝ, ContinuousOn γ (Set.Icc 0 1) ∧ γ 0 = p ∧
      ∀ r ∈ Set.Ioc (0 : ℝ) 1, γ r ∈ X := by
  let D := Real.semialgebraicOMinimalStructure
  let R : Set (Fin (1 + n) → ℝ) :=
    {z | 0 < eval z (MvPolynomial.X 0)} ∩
    ((fun z : Fin (1 + n) → ℝ ↦ fun j : Fin n ↦ z (Fin.natAdd 1 j)) ⁻¹' X) ∩
    {z | eval z (∑ j : Fin n, (MvPolynomial.X (Fin.natAdd 1 j) - C (p j)) ^ 2) <
      eval z ((MvPolynomial.X 0) ^ 2)}
  have hR_sa : TauCeti.IsSemialgebraic R :=
    ((TauCeti.isSemialgebraic_eval_pos (MvPolynomial.X 0)).inter
      (hX.preimage_comp fun j : Fin n ↦ Fin.natAdd 1 j)).inter
      (TauCeti.isSemialgebraic_eval_lt _ _)
  have hR_def : D.IsDefinable R :=
    Real.mem_semialgebraicOMinimalStructure_definableSets_iff.mpr hR_sa
  obtain ⟨s, hs_map, hs_sel⟩ := Real.OMinimalStructure.exists_definableMap_skolem hR_def
  -- Partition `Fin 1 → ℝ` into `C⁰` cells on which each `w ↦ s w j` is continuous
  obtain ⟨𝒟, h𝒟, _, _, h𝒟_cont⟩ := Real.OMinimalStructure.exists_cellPartition_continuous_fin
    (D := D) ∅ (fun _ h ↦ absurd h (Finset.notMem_empty _))
    (fun _ : Fin n ↦ Set.univ) (fun j : Fin n ↦ fun w : Fin 1 → ℝ ↦ s w j) (hs_map.2)
  -- By finiteness of `𝒟`, some cell `C ∈ 𝒟` meets `(0, δ)` for every `δ > 0`
  have hex_cell : ∃ C ∈ 𝒟, ∀ δ : ℝ, 0 < δ →
      ∃ t ∈ Set.Ioo (0 : ℝ) δ, (fun _ : Fin 1 ↦ t) ∈ C := by
    by_contra hall
    push Not at hall
    choose δ hδ_pos hδ_miss using fun C : 𝒟 ↦ hall C.1 C.2
    have hfin : (𝒟.attach : Set 𝒟).Finite := Finset.finite_toSet _
    let δ₀ : ℝ := if hne : 𝒟.attach.Nonempty then
      𝒟.attach.inf' hne (fun C ↦ δ C) else 1
    have hδ₀_pos : 0 < δ₀ := by
      dsimp only [δ₀]
      split_ifs with hne
      · rw [Finset.lt_inf'_iff]; intro C _; exact hδ_pos C
      · exact zero_lt_one
    let t₀ : ℝ := δ₀ / 2
    have ht₀_pos : 0 < t₀ := half_pos hδ₀_pos
    have hcov : (fun _ : Fin 1 ↦ t₀) ∈ ⋃ C ∈ 𝒟, C := h𝒟.2.2 ▸ Set.mem_univ _
    obtain ⟨C, hC𝒟, ht₀C⟩ := Set.mem_iUnion₂.mp hcov
    have hne : 𝒟.attach.Nonempty := ⟨⟨C, hC𝒟⟩, Finset.mem_attach _ _⟩
    have hle_δ : δ₀ ≤ δ ⟨C, hC𝒟⟩ := by
      simp only [δ₀, hne, ↓reduceDIte]
      exact Finset.inf'_le (fun C ↦ δ C) (Finset.mem_attach _ _)
    exact hδ_miss ⟨C, hC𝒟⟩ t₀ ⟨ht₀_pos, lt_of_lt_of_le (half_lt_self hδ₀_pos) hle_δ⟩ ht₀C
  obtain ⟨C, hC𝒟, hC_near⟩ := hex_cell
  obtain ⟨τ, hCcell⟩ := h𝒟.1 C hC𝒟
  obtain ⟨δ, hδ_pos, hIoc_sub⟩ :=
    exists_Ioc_subset_of_isConnected_fin_one hCcell.isConnected hC_near
  have hs_cont : ContinuousOn (fun t : ℝ ↦ s (fun _ : Fin 1 ↦ t)) (Set.Ioc 0 δ) := by
    rw [continuousOn_pi]
    intro j
    have hj_cont : ContinuousOn (fun w : Fin 1 → ℝ ↦ s w j) C :=
      h𝒟_cont C hC𝒟 j (Set.subset_univ C)
    exact hj_cont.comp (continuous_pi fun _ ↦ continuous_id).continuousOn hIoc_sub
  -- For every `t > 0`, the fiber over `w = (fun _ ↦ t)` is nonempty, so `s w` satisfies `R`
  have hs_spec : ∀ t : ℝ, 0 < t →
      s (fun _ : Fin 1 ↦ t) ∈ X ∧ ∑ j : Fin n, (s (fun _ : Fin 1 ↦ t) j - p j) ^ 2 < t ^ 2 := by
    intro t ht
    have hfib : ∃ x : Fin n → ℝ, Fin.append (fun _ : Fin 1 ↦ t) x ∈ R := by
      let r : ℝ := t / ((n : ℝ) + 1)
      have hr : 0 < r := div_pos ht (by positivity)
      obtain ⟨x, hxX, hdist⟩ := Metric.mem_closure_iff.mp hp r hr
      refine ⟨x, ⟨⟨?_, ?_⟩, ?_⟩⟩
      · simp only [mem_ofPred_eq, eval_X]
        exact ht
      · simpa [Fin.append_right] using hxX
      · simp only [mem_ofPred_eq, eval_sum, eval_pow, map_sub, eval_X, eval_C, Fin.append_right]
        change ∑ j : Fin n, (x j - p j) ^ 2 < t ^ 2
        have hterm : ∀ j : Fin n, (x j - p j) ^ 2 ≤ r ^ 2 := by
          intro j
          have habs : |x j - p j| ≤ r := by
            have h1 : dist (x j) (p j) ≤ dist p x :=
              (dist_le_pi_dist x p j).trans_eq (dist_comm x p)
            rw [Real.dist_eq] at h1
            exact h1.trans hdist.le
          nlinarith [abs_nonneg (x j - p j), sq_abs (x j - p j)]
        calc ∑ j : Fin n, (x j - p j) ^ 2
            ≤ ∑ _j : Fin n, r ^ 2 := Finset.sum_le_sum fun j _ ↦ hterm j
          _ = (n : ℝ) * r ^ 2 := by simp
          _ < t ^ 2 := by
              have h1 : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
              have h2 : (n : ℝ) * r ^ 2 ≤ t ^ 2 := by
                dsimp only [r]
                rw [div_pow]
                have hden : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
                rw [mul_div_assoc', div_le_iff₀ hden]
                nlinarith [sq_nonneg t]
              have h3 : (n : ℝ) < ((n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
              by_cases ht0 : t = 0
              · linarith
              · have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht0
                dsimp only [r]
                rw [div_pow, mul_div_assoc', div_lt_iff₀ (by positivity)]
                nlinarith
    have hmem := hs_sel (fun _ : Fin 1 ↦ t) hfib
    refine ⟨?_, ?_⟩
    · simpa [R, Fin.append_right] using hmem.1.2
    · have h2 := hmem.2
      simp only [mem_ofPred_eq, eval_sum, eval_pow, map_sub, eval_X, eval_C, Fin.append_right]
        at h2
      exact h2
  -- Show `s (fun _ ↦ t) → p` as `t → 0+`
  have hs_lim : Tendsto (fun t : ℝ ↦ s (fun _ : Fin 1 ↦ t)) (𝓝[>] 0) (𝓝 p) := by
    rw [tendsto_pi_nhds]
    intro j
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    refine ⟨ε, hε, fun t ht_pos ht_dist ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos] at ht_dist
    have hsq := (hs_spec t ht_pos).2
    have hterm_le : (s (fun _ : Fin 1 ↦ t) j - p j) ^ 2 ≤
        ∑ k : Fin n, (s (fun _ : Fin 1 ↦ t) k - p k) ^ 2 :=
      Finset.single_le_sum (f := fun k : Fin n ↦ (s (fun _ : Fin 1 ↦ t) k - p k) ^ 2)
        (fun k _ ↦ sq_nonneg _) (Finset.mem_univ j)
    have hlt_sq : (s (fun _ : Fin 1 ↦ t) j - p j) ^ 2 < t ^ 2 := hterm_le.trans_lt hsq
    rw [Real.dist_eq]
    nlinarith [hε, ht_pos.out, abs_nonneg (s (fun _ : Fin 1 ↦ t) j - p j),
      sq_abs (s (fun _ : Fin 1 ↦ t) j - p j)]
  -- Assemble `γ : ℝ → Fin n → ℝ` on `[0, 1]`
  let γ : ℝ → Fin n → ℝ := fun r ↦ if r ≤ 0 then p else s (fun _ : Fin 1 ↦ r * δ)
  refine ⟨γ, ?_, by simp [γ], fun r hr ↦ ?_⟩
  · intro r hr
    rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
    · rw [ContinuousWithinAt, show γ 0 = p by simp [γ]]
      have hnhds : 𝓝[Set.Icc (0 : ℝ) 1] 0 = pure (0 : ℝ) ⊔ 𝓝[Set.Ioo (0 : ℝ) 1] 0 := by
        rw [← Set.insert_left_Ioc zero_le_one, nhdsWithin_insert]
        congr 1
        have h1 : 𝓝[Set.Ioc (0 : ℝ) 1] 0 = 𝓝[>] 0 := by
          rw [← Set.Ioi_inter_Iic, Set.inter_comm]
          exact nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (Iic_mem_nhds zero_lt_one))
        have h2 : 𝓝[Set.Ioo (0 : ℝ) 1] 0 = 𝓝[>] 0 := by
          rw [← Set.Ioi_inter_Iio, Set.inter_comm]
          exact nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))
        rw [h1, h2]
      rw [hnhds, tendsto_sup]
      refine ⟨tendsto_pure_nhds γ 0 |>.mono_right (by simp [γ]), ?_⟩
      have hev : γ =ᶠ[𝓝[Set.Ioo (0 : ℝ) 1] 0] fun u ↦ s (fun _ : Fin 1 ↦ u * δ) := by
        filter_upwards [self_mem_nhdsWithin] with u hu
        simp [γ, not_le.mpr hu.1]
      rw [tendsto_congr' hev]
      have hmul_tendsto : Tendsto (fun u : ℝ ↦ u * δ) (𝓝[Set.Ioo (0 : ℝ) 1] 0) (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · exact ((continuous_id.mul continuous_const).tendsto' 0 0 (zero_mul δ)).mono_left
            nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with u hu
          exact mul_pos hu.1 hδ_pos
      exact hs_lim.comp hmul_tendsto
    · have hopen : Set.Ioc (0 : ℝ) 1 ∈ 𝓝[Set.Icc (0 : ℝ) 1] r := by
        have hsub : Set.Icc (0 : ℝ) 1 ∩ Set.Ioi 0 ⊆ Set.Ioc 0 1 := fun u hu ↦ ⟨hu.2, hu.1.2⟩
        exact Filter.mem_of_superset (inter_mem self_mem_nhdsWithin
          (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hr_pos))) hsub
      have hev : γ =ᶠ[𝓝[Set.Icc (0 : ℝ) 1] r] fun u ↦ s (fun _ : Fin 1 ↦ u * δ) := by
        filter_upwards [hopen] with u hu
        simp [γ, not_le.mpr hu.1]
      rw [ContinuousWithinAt, show γ r = s (fun _ : Fin 1 ↦ r * δ) by simp [γ, not_le.mpr hr_pos],
        tendsto_congr' hev]
      have hmaps : MapsTo (fun u : ℝ ↦ u * δ) (Set.Ioc 0 1) (Set.Ioc 0 δ) := fun u hu ↦
        ⟨mul_pos hu.1 hδ_pos, by nlinarith [hu.2]⟩
      have hcomp := (hs_cont.comp (continuous_id.mul continuous_const).continuousOn hmaps) r
        ⟨hr_pos, hr.2⟩
      exact hcomp.mono_left (nhdsWithin_le_of_mem hopen)
  · simp only [γ, not_le.mpr hr.1, ↓reduceIte]
    exact (hs_spec (r * δ) (mul_pos hr.1 hδ_pos)).1

/-- **Path-connectedness of connected semialgebraic sets (`\label{subs:path}`)**: Every connected
semialgebraic subset `S ⊆ Fin n → ℝ` is path-connected. -/
theorem isPathConnected_of_isConnected_of_isSemialgebraic {n : ℕ} {S : Set (Fin n → ℝ)}
    (hconn : IsConnected S) (hsa : TauCeti.IsSemialgebraic S) :
    IsPathConnected S := by
  classical
  let D := Real.semialgebraicOMinimalStructure
  have hS_def : D.IsDefinable S :=
    Real.mem_semialgebraicOMinimalStructure_definableSets_iff.mpr hsa
  obtain ⟨𝒟, h𝒟, hcompat⟩ := Real.OMinimalStructure.exists_cellPartition_zero (D := D) {S}
    fun A hA ↦ by rw [Finset.mem_singleton.mp hA]; exact hS_def
  let 𝒟S : Finset (Set (Fin n → ℝ)) := 𝒟.filter fun C ↦ C ⊆ S
  have hS_eq : ⋃ C ∈ 𝒟S, C = S := by
    ext x
    simp only [𝒟S, Set.mem_iUnion, exists_prop, Finset.mem_filter]
    constructor
    · rintro ⟨C, ⟨_, hCS⟩, hxC⟩; exact hCS hxC
    · intro hxS
      have hmem : x ∈ ⋃ C ∈ 𝒟, C := h𝒟.2.2 ▸ Set.mem_univ x
      obtain ⟨C, hC𝒟, hxC⟩ := Set.mem_iUnion₂.mp hmem
      refine ⟨C, ⟨hC𝒟, ?_⟩, hxC⟩
      rcases hcompat C hC𝒟 S (Finset.mem_singleton_self S) with h | hd
      · exact h
      · exact False.elim (Set.disjoint_left.mp hd hxC hxS)
  obtain ⟨x₀, hx₀S⟩ := hconn.1
  let P : Set (Fin n → ℝ) := {y ∈ S | JoinedIn S x₀ y}
  let Q : Set (Fin n → ℝ) := S \ P
  have hcell_split : ∀ C ∈ 𝒟S, C ⊆ P ∨ Disjoint C P := by
    intro C hC
    have hC𝒟 : C ∈ 𝒟 := (Finset.mem_filter.mp hC).1
    have hCS : C ⊆ S := (Finset.mem_filter.mp hC).2
    obtain ⟨τ, hCcell⟩ := h𝒟.1 C hC𝒟
    have hC_path : IsPathConnected C := hCcell.isPathConnected
    by_cases hmeet : (C ∩ P).Nonempty
    · left
      obtain ⟨z, hzC, hzP⟩ := hmeet
      intro y hyC
      refine ⟨hCS hyC, hzP.2.trans ?_⟩
      exact (hC_path.joinedIn z hzC y hyC).mono hCS
    · right
      rwa [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hmeet
  let 𝒟P : Finset (Set (Fin n → ℝ)) := 𝒟S.filter fun C ↦ C ⊆ P
  let 𝒟Q : Finset (Set (Fin n → ℝ)) := 𝒟S.filter fun C ↦ ¬ C ⊆ P
  have hP_eq : P = ⋃ C ∈ 𝒟P, C := by
    ext x
    simp only [𝒟P, Set.mem_iUnion, exists_prop, Finset.mem_filter]
    constructor
    · intro hxP
      have hxS : x ∈ ⋃ C ∈ 𝒟S, C := hS_eq.symm ▸ hxP.1
      obtain ⟨C, hC, hxC⟩ := Set.mem_iUnion₂.mp hxS
      refine ⟨C, ⟨hC, ?_⟩, hxC⟩
      rcases hcell_split C hC with hsub | hdisj
      · exact hsub
      · exact False.elim (Set.disjoint_left.mp hdisj hxC hxP)
    · rintro ⟨C, ⟨_, hCP⟩, hxC⟩; exact hCP hxC
  have hQ_eq : Q = ⋃ C ∈ 𝒟Q, C := by
    ext x
    simp only [Q, 𝒟Q, Set.mem_sdiff, Set.mem_iUnion, exists_prop, Finset.mem_filter]
    constructor
    · rintro ⟨hxS, hxnP⟩
      have hxS' : x ∈ ⋃ C ∈ 𝒟S, C := hS_eq.symm ▸ hxS
      obtain ⟨C, hC, hxC⟩ := Set.mem_iUnion₂.mp hxS'
      exact ⟨C, ⟨hC, fun hCP ↦ hxnP (hCP hxC)⟩, hxC⟩
    · rintro ⟨C, ⟨hC, hCnP⟩, hxC⟩
      refine ⟨(Finset.mem_filter.mp hC).2 hxC, fun hxP ↦ ?_⟩
      rcases hcell_split C hC with hCP | hdisj
      · exact hCnP hCP
      · exact Set.disjoint_left.mp hdisj hxC hxP
  -- Show `Q = ∅` by connectedness of `S` and Curve Selection on the cells of `𝒟S`
  have hQ_empty : Q = ∅ := by
    by_contra hQ_ne
    change Q ≠ ∅ at hQ_ne
    rw [← Set.nonempty_iff_ne_empty] at hQ_ne
    have hP_ne : P.Nonempty := ⟨x₀, hx₀S, JoinedIn.refl hx₀S⟩
    have hsep : (S ∩ (closure P ∩ closure Q)).Nonempty := by
      by_contra hdisj_cl
      rw [Set.not_nonempty_iff_eq_empty] at hdisj_cl
      have hsub := isPreconnected_iff_subset_of_disjoint_closed.mp hconn.2
        (closure P) (closure Q) isClosed_closure isClosed_closure
        (fun x hx ↦ by
          by_cases hxP : x ∈ P
          · exact Or.inl (subset_closure hxP)
          · exact Or.inr (subset_closure ⟨hx, hxP⟩))
        hdisj_cl
      rcases hsub with hSP | hSQ
      · obtain ⟨q, hqQ⟩ := hQ_ne
        have hmem : q ∈ S ∩ (closure P ∩ closure Q) :=
          ⟨hqQ.1, hSP hqQ.1, subset_closure hqQ⟩
        rw [hdisj_cl] at hmem
        exact hmem
      · obtain ⟨z, hzP⟩ := hP_ne
        have hmem : z ∈ S ∩ (closure P ∩ closure Q) :=
          ⟨hzP.1, subset_closure hzP, hSQ hzP.1⟩
        rw [hdisj_cl] at hmem
        exact hmem
    obtain ⟨p, hpS, hp_clP, hp_clQ⟩ := hsep
    -- Helper: if `p ∈ closure C ∩ S` for `C ∈ 𝒟S`, then `p ∈ P ↔ C ⊆ P`
    have hclosure_bridge : ∀ C ∈ 𝒟S, ∀ p ∈ closure C ∩ S, p ∈ P ↔ C ⊆ P := by
      intro C hC p ⟨hp_cl, hpS⟩
      have hC𝒟 : C ∈ 𝒟 := (Finset.mem_filter.mp hC).1
      have hCS : C ⊆ S := (Finset.mem_filter.mp hC).2
      obtain ⟨τ, hCcell⟩ := h𝒟.1 C hC𝒟
      have hC_sa : TauCeti.IsSemialgebraic C :=
        Real.mem_semialgebraicOMinimalStructure_definableSets_iff.mp hCcell.isDefinable
      obtain ⟨γ, hγ_cont, hγ0, hγ_in⟩ := exists_continuous_curve_of_mem_closure hC_sa hp_cl
      have hγ_maps : MapsTo γ (Set.Icc 0 1) S := by
        intro r hr
        rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
        · rwa [hγ0]
        · exact hCS (hγ_in r ⟨hr_pos, hr.2⟩)
      have hjoin : JoinedIn S p (γ 1) :=
        ⟨⟨⟨fun t : unitInterval ↦ γ t, continuousOn_iff_continuous_domRestrict.mp hγ_cont⟩,
          hγ0, rfl⟩, fun t ↦ hγ_maps t.2⟩
      have hγ1C : γ 1 ∈ C := hγ_in 1 ⟨zero_lt_one, le_rfl⟩
      constructor
      · intro hpP
        rcases hcell_split C hC with hsub | hdisj
        · exact hsub
        · exact False.elim (Set.disjoint_left.mp hdisj hγ1C ⟨hCS hγ1C, hpP.2.trans hjoin⟩)
      · intro hCP
        exact ⟨hpS, (hCP hγ1C).2.trans hjoin.symm⟩
    rw [hP_eq] at hp_clP
    simp only [← Finset.mem_coe] at hp_clP
    rw [Set.Finite.closure_biUnion (Finset.finite_toSet 𝒟P) (fun C ↦ C)] at hp_clP
    obtain ⟨C₁, hC₁_𝒟P, hp_clC₁⟩ := Set.mem_iUnion₂.mp hp_clP
    have hC₁_𝒟S : C₁ ∈ 𝒟S := (Finset.mem_filter.mp hC₁_𝒟P).1
    have hC₁P : C₁ ⊆ P := (Finset.mem_filter.mp hC₁_𝒟P).2
    have hpP : p ∈ P := (hclosure_bridge C₁ hC₁_𝒟S p ⟨hp_clC₁, hpS⟩).mpr hC₁P
    rw [hQ_eq] at hp_clQ
    simp only [← Finset.mem_coe] at hp_clQ
    rw [Set.Finite.closure_biUnion (Finset.finite_toSet 𝒟Q) (fun C ↦ C)] at hp_clQ
    obtain ⟨C₂, hC₂_𝒟Q, hp_clC₂⟩ := Set.mem_iUnion₂.mp hp_clQ
    have hC₂_𝒟S : C₂ ∈ 𝒟S := (Finset.mem_filter.mp hC₂_𝒟Q).1
    have hC₂nP : ¬ C₂ ⊆ P := (Finset.mem_filter.mp hC₂_𝒟Q).2
    exact hC₂nP ((hclosure_bridge C₂ hC₂_𝒟S p ⟨hp_clC₂, hpS⟩).mp hpP)
  refine ⟨x₀, hx₀S, fun y hyS ↦ ?_⟩
  by_contra hyn
  have hyQ : y ∈ Q := ⟨hyS, fun hyP ↦ hyn hyP.2⟩
  rw [hQ_empty] at hyQ
  exact hyQ

end CurveSelectionAndPathConnected

end Papers.arxiv_2610_01029
