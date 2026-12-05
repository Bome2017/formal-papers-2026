module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongqiang Yang, Nada Wu, "Axioms of
   Continuous Separation", arXiv:2608.13086, https://arxiv.org/abs/2608.13086. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13086.Defs
public import Papers.arxiv_2608_13086.CT4CompactCP
public import PaperLib.Topology.Metrizable.HilbertCube
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.InductiveDimension.Classes
public import Mathlib.Topology.Instances.CantorSet

import PaperLib.Topology.Instances.BrouwerCantor
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Examples of $CT_4$-Spaces: Cubes, Spheres, Cantor Space, and Compact 0-Dimensional Spaces

This module formalizes Section 3b of Yang and Wu ("Axioms of Continuous Separation", §3):
finite cubes $[0, 1]^n$ and the Hilbert cube $[0, 1]^\mathbb{N}$ are $CT_4$ (`cube`), unit
spheres $\mathbb{S}^n$ have the closure property and are $CT_4$ (`sphere`), the Cantor space
$2^\mathbb{N}$ with the $3^{-(n+1)}$ metric has distinct pairwise distances from any base point
and therefore its compact subsets have CP (`Cantor-space`), and every compact $0$-dimensional
metric space embeds into Cantor space and is $CT_4$ (`0-dim-CT4`).

## Main declarations

- `Papers.arxiv_2608_13086.ct4Space_unitInterval_fin`: $[0, 1]^n$ is $CT_4$ for every
  $n \in \mathbb{N}$ (`cube`).
- `Papers.arxiv_2608_13086.ct4Space_hilbertCube`: `TopologicalSpace.HilbertCube` is $CT_4$
  (`cube`).
- `Papers.arxiv_2608_13086.hasClosureProperty_sphere`,
  `Papers.arxiv_2608_13086.ct4Space_sphere`: $\mathbb{S}^n$ has CP and is $CT_4$ (`sphere`).
- `Papers.arxiv_2608_13086.CantorSeq`,
  `Papers.arxiv_2608_13086.dist_cantorSeq`,
  `Papers.arxiv_2608_13086.cantorSeqHomeomorph`,
  `Papers.arxiv_2608_13086.cantorSeq_dist_ne_of_ne`,
  `Papers.arxiv_2608_13086.hasClosureProperty_compact_cantorSeq`,
  `Papers.arxiv_2608_13086.ct4Space_nat_bool`,
  `Papers.arxiv_2608_13086.ct4Space_cantorSet`: Cantor space metric, distinct-distance property,
  CP on compact subsets, and $CT_4$ for `ℕ → Bool` and `cantorSet` (`Cantor-space`).
- `Papers.arxiv_2608_13086.ct4Space_of_compact_zeroDimensional_metric`: every compact
  $0$-dimensional metric space is $CT_4$ (`0-dim-CT4`).

## Source correspondence

- `Axioms-of-contiuous-separation_2.tex` (`arXiv:2608.13086`):
  - Example `cube` (L512–517): `ct4Space_unitInterval_fin`, `ct4Space_hilbertCube`.
  - Example `sphere` (L520–554): `hasClosureProperty_sphere`, `ct4Space_sphere`.
  - Example `Cantor-space` (L556–569): `CantorSeq`, `cantorSeqHomeomorph`,
    `cantorSeq_dist_ne_of_ne`, `hasClosureProperty_compact_cantorSeq`, `ct4Space_nat_bool`,
    `ct4Space_cantorSet`.
  - Theorem `0-dim-CT4` (L571–576): `ct4Space_of_compact_zeroDimensional_metric`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_13086

open Filter Function Set TopologicalSpace Topology
open scoped ENNReal

/-! ### Finite Cubes and the Hilbert Cube (`cube`) -/

section Cubes

private def unitEuclidCube (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, x i ∈ Set.Icc (0 : ℝ) 1}

private lemma convex_unitEuclidCube (n : ℕ) : Convex ℝ (unitEuclidCube n) := by
  intro x hx y hy a b ha hb hab i
  simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
    convex_Icc (0 : ℝ) 1 (hx i) (hy i) ha hb hab

/-- Example `cube` (finite case): for every $n \in \mathbb{N}$, $[0, 1]^n$ is $CT_4$. -/
theorem ct4Space_unitInterval_fin (n : ℕ) : CT4Space (Fin n → Set.Icc (0 : ℝ) 1) := by
  have _ : CompactSpace (Set.Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  let f : (Fin n → Set.Icc (0 : ℝ) 1) → unitEuclidCube n :=
    fun a ↦ ⟨(EuclideanSpace.equiv (Fin n) ℝ).symm (fun i ↦ (a i : ℝ)), fun i ↦ (a i).2⟩
  let g : unitEuclidCube n → (Fin n → Set.Icc (0 : ℝ) 1) :=
    fun x i ↦ ⟨x.1 i, x.2 i⟩
  let heqv : (Fin n → Set.Icc (0 : ℝ) 1) ≃ unitEuclidCube n :=
    { toFun := f
      invFun := g
      left_inv := fun a ↦ by ext i; rfl
      right_inv := fun x ↦ by apply Subtype.ext; ext i; rfl }
  have hf_cont : Continuous heqv := Continuous.subtype_mk
    ((EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp
      (continuous_pi fun i ↦ continuous_subtype_val.comp (continuous_apply i))) _
  let e : (Fin n → Set.Icc (0 : ℝ) 1) ≃ₜ unitEuclidCube n :=
    Continuous.homeoOfEquivCompactToT2 (f := heqv) hf_cont
  have _ : CompactSpace (unitEuclidCube n) := e.compactSpace
  have hcomp : IsCompact (unitEuclidCube n) := isCompact_iff_compactSpace.mpr inferInstance
  have _ : CT4Space (unitEuclidCube n) :=
    ct4Space_of_compact_convex_hilbert hcomp (convex_unitEuclidCube n)
  exact ct4Space_of_homeomorph e.symm

private noncomputable def scaledHilbertCube : Set (lp (fun _ : ℕ ↦ ℝ) 2) :=
  {x | ∀ n : ℕ, x n ∈ Set.Icc (0 : ℝ) (1 / ((n : ℝ) + 1))}

private lemma convex_scaledHilbertCube : Convex ℝ scaledHilbertCube := by
  intro x hx y hy a b ha hb hab n
  change (a • x + b • y) n ∈ Set.Icc (0 : ℝ) (1 / ((n : ℝ) + 1))
  rw [lp.coeFn_add, lp.coeFn_smul, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul]
  exact convex_Icc (0 : ℝ) (1 / ((n : ℝ) + 1)) (hx n) (hy n) ha hb hab

private lemma summable_inv_nat_add_one_sq :
    Summable (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) ^ (2 : ℝ)) := by
  have h : Summable (fun n : ℕ ↦ 1 / |(n : ℝ) + 1| ^ (2 : ℝ)) :=
    (Real.summable_one_div_nat_add_rpow 1 2).mpr (by norm_num)
  refine h.congr fun n ↦ ?_
  have hpos : 0 < (n : ℝ) + 1 := by positivity
  rw [abs_of_pos hpos, one_div, one_div, Real.inv_rpow hpos.le]

private lemma memℓp_hilbertCube_scale (a : TopologicalSpace.HilbertCube) :
    Memℓp (fun n : ℕ ↦ (a n : ℝ) / ((n : ℝ) + 1)) 2 := by
  have hbound : Memℓp (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) 2 := by
    rw [memℓp_gen_iff (by norm_num)]
    refine summable_inv_nat_add_one_sq.congr fun n ↦ ?_
    rw [Real.norm_of_nonneg (by positivity), show (2 : ℝ≥0∞).toReal = 2 by norm_num]
  refine hbound.mono fun n ↦ ?_
  rw [Real.norm_of_nonneg (div_nonneg (a n).2.1 (by positivity))]
  exact div_le_div_of_nonneg_right (a n).2.2 (by positivity)

private noncomputable def toScaledCubeLp (a : TopologicalSpace.HilbertCube) :
    lp (fun _ : ℕ ↦ ℝ) 2 :=
  ⟨fun n ↦ (a n : ℝ) / ((n : ℝ) + 1), memℓp_hilbertCube_scale a⟩

private noncomputable def toScaledCube (a : TopologicalSpace.HilbertCube) :
    scaledHilbertCube :=
  ⟨toScaledCubeLp a, fun n ↦
    ⟨div_nonneg (a n).2.1 (by positivity),
     div_le_div_of_nonneg_right (a n).2.2 (by positivity)⟩⟩

private noncomputable def ofScaledCube (x : scaledHilbertCube) :
    TopologicalSpace.HilbertCube :=
  fun n ↦ ⟨((n : ℝ) + 1) * x.1 n,
    mul_nonneg (by positivity) (x.2 n).1,
    by
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      calc ((n : ℝ) + 1) * x.1 n
          ≤ ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left (x.2 n).2 hpos.le
        _ = 1 := mul_one_div_cancel hpos.ne'⟩

private lemma continuous_toScaledCubeLp : Continuous toScaledCubeLp := by
  rw [continuous_iff_continuousAt]
  intro a₀
  rw [Metric.continuousAt_iff']
  intro ε hε
  have hsum : Summable (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) ^ 2) := by
    simpa [Real.rpow_two] using summable_inv_nat_add_one_sq
  have htail : Tendsto
      (fun N ↦ (∑' n : ℕ, (1 / ((n : ℝ) + 1)) ^ 2) -
        ∑ n ∈ Finset.range N, (1 / ((n : ℝ) + 1)) ^ 2)
      atTop (𝓝 0) := by
    convert
      (tendsto_const_nhds (x := ∑' n : ℕ, (1 / ((n : ℝ) + 1)) ^ 2)).sub
        hsum.hasSum.tendsto_sum_nat
    exact (sub_self _).symm
  obtain ⟨N, hN⟩ := (Metric.tendsto_nhds.mp htail (ε ^ 2 / 2) (by positivity)).exists
  have htail_lt : ∑' n : ℕ, (1 / ((n : ℝ) + 1)) ^ 2 -
      ∑ n ∈ Finset.range N, (1 / ((n : ℝ) + 1)) ^ 2 < ε ^ 2 / 2 := by
    have hle := hsum.sum_le_tsum (Finset.range N) (fun _ _ ↦ by positivity)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr hle)] at hN
    exact hN
  let δ : ℝ := ε / (2 * ((N : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  have hnhds : ∀ᶠ a in 𝓝 a₀, ∀ i ∈ Finset.range N, dist (a i) (a₀ i) < δ :=
    (Filter.eventually_all_finite (Finset.range N).finite_toSet).mpr fun i _ ↦
      Metric.tendsto_nhds.mp ((continuous_apply i).continuousAt.tendsto) δ hδ
  refine hnhds.mono fun a ha ↦ ?_
  rw [dist_eq_norm]
  have hnorm_le : ‖toScaledCubeLp a - toScaledCubeLp a₀‖ ≤ (7 / 8 : ℝ) * ε := by
    refine lp.norm_le_of_forall_sum_le (by norm_num) (by positivity) fun s ↦ ?_
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [h2, ← Finset.sum_inter_add_sum_sdiff s (Finset.range N)]
    have h1_sum : ∑ i ∈ s ∩ Finset.range N,
        ‖(toScaledCubeLp a - toScaledCubeLp a₀) i‖ ^ (2 : ℝ) ≤ ε ^ 2 / 4 := by
      have hterm : ∀ i ∈ s ∩ Finset.range N,
          ‖(toScaledCubeLp a - toScaledCubeLp a₀) i‖ ^ (2 : ℝ) ≤ δ ^ 2 := fun i hi ↦ by
        have hlt : |(a i : ℝ) - (a₀ i : ℝ)| < δ := by
          simpa [Subtype.dist_eq, Real.dist_eq] using ha i (Finset.mem_inter.mp hi).2
        have hpos : (1 : ℝ) ≤ (i : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) i]
        have hdiv : |(a i : ℝ) / ((i : ℝ) + 1) - (a₀ i : ℝ) / ((i : ℝ) + 1)| ≤ δ := by
          rw [← sub_div, abs_div, abs_of_pos (show (0 : ℝ) < (i : ℝ) + 1 by positivity)]
          exact (div_le_self (abs_nonneg _) hpos).trans hlt.le
        rw [Real.rpow_two, lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs]
        change |((a i : ℝ) / ((i : ℝ) + 1) - (a₀ i : ℝ) / ((i : ℝ) + 1))| ^ 2 ≤ δ ^ 2
        exact sq_le_sq' (by linarith [abs_nonneg ((a i : ℝ) / ((i : ℝ) + 1) -
          (a₀ i : ℝ) / ((i : ℝ) + 1))]) hdiv
      have hcard : ((s ∩ Finset.range N).card : ℝ) ≤ N := by
        exact_mod_cast (Finset.card_le_card Finset.inter_subset_right).trans_eq
          (Finset.card_range N)
      have hNδ : (N : ℝ) * δ ^ 2 ≤ ε ^ 2 / 4 := by
        have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
        have hne : (N : ℝ) + 1 ≠ 0 := by positivity
        have h1 : (N : ℝ) ≤ ((N : ℝ) + 1) ^ 2 := by nlinarith only [hN0, sq_nonneg (N : ℝ)]
        calc (N : ℝ) * δ ^ 2
            = ((N : ℝ) / ((N : ℝ) + 1) ^ 2) * (ε ^ 2 / 4) := by
                dsimp only [δ]; field_simp; ring
          _ ≤ 1 * (ε ^ 2 / 4) := mul_le_mul_of_nonneg_right
                (div_le_one_of_le₀ h1 (by positivity)) (by positivity)
          _ = ε ^ 2 / 4 := one_mul _
      calc ∑ i ∈ s ∩ Finset.range N,
            ‖(toScaledCubeLp a - toScaledCubeLp a₀) i‖ ^ (2 : ℝ)
          ≤ ∑ _ ∈ s ∩ Finset.range N, δ ^ 2 := Finset.sum_le_sum hterm
        _ = ((s ∩ Finset.range N).card : ℝ) * δ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (N : ℝ) * δ ^ 2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg δ)
        _ ≤ ε ^ 2 / 4 := hNδ
    have h2_sum : ∑ i ∈ s \ Finset.range N,
        ‖(toScaledCubeLp a - toScaledCubeLp a₀) i‖ ^ (2 : ℝ) ≤ ε ^ 2 / 2 := by
      have hterm : ∀ i ∈ s \ Finset.range N,
          ‖(toScaledCubeLp a - toScaledCubeLp a₀) i‖ ^ (2 : ℝ) ≤
            (1 / ((i : ℝ) + 1)) ^ 2 := fun i _ ↦ by
        rw [Real.rpow_two, lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs]
        change |((a i : ℝ) / ((i : ℝ) + 1) - (a₀ i : ℝ) / ((i : ℝ) + 1))| ^ 2 ≤
          (1 / ((i : ℝ) + 1)) ^ 2
        have ha1 : 0 ≤ (a i : ℝ) / ((i : ℝ) + 1) := div_nonneg (a i).2.1 (by positivity)
        have ha2 : (a i : ℝ) / ((i : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
          div_le_div_of_nonneg_right (a i).2.2 (by positivity)
        have ha01 : 0 ≤ (a₀ i : ℝ) / ((i : ℝ) + 1) := div_nonneg (a₀ i).2.1 (by positivity)
        have ha02 : (a₀ i : ℝ) / ((i : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
          div_le_div_of_nonneg_right (a₀ i).2.2 (by positivity)
        have habs : |((a i : ℝ) / ((i : ℝ) + 1) - (a₀ i : ℝ) / ((i : ℝ) + 1))| ≤
            1 / ((i : ℝ) + 1) := abs_le.mpr ⟨by linarith, by linarith⟩
        exact sq_le_sq' (by linarith [abs_nonneg ((a i : ℝ) / ((i : ℝ) + 1) -
          (a₀ i : ℝ) / ((i : ℝ) + 1))]) habs
      have hle_tail : ∑ i ∈ s \ Finset.range N, (1 / ((i : ℝ) + 1)) ^ 2 ≤
          ∑' n : ℕ, (1 / ((n : ℝ) + 1)) ^ 2 -
            ∑ n ∈ Finset.range N, (1 / ((n : ℝ) + 1)) ^ 2 := by
        have hunion := Finset.sum_union (f := fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) ^ 2)
          (disjoint_sdiff_self_right : Disjoint (Finset.range N) (s \ Finset.range N))
        have htot := hsum.sum_le_tsum (Finset.range N ∪ (s \ Finset.range N))
          (fun _ _ ↦ by positivity)
        linarith only [hunion, htot]
      exact (Finset.sum_le_sum hterm).trans (hle_tail.trans htail_lt.le)
    have hrhs : ε ^ 2 / 4 + ε ^ 2 / 2 ≤ ((7 / 8 : ℝ) * ε) ^ (2 : ℝ) := by
      rw [Real.rpow_two]
      nlinarith only [sq_nonneg ε]
    linarith only [h1_sum, h2_sum, hrhs]
  exact hnorm_le.trans_lt (by linarith only [hε])

/-- Example `cube` ($\mathbb{N}$ case): the Hilbert cube $[0, 1]^\mathbb{N}$ is $CT_4$. -/
theorem ct4Space_hilbertCube : CT4Space TopologicalSpace.HilbertCube := by
  have _ : CompactSpace TopologicalSpace.HilbertCube := Pi.compactSpace
  let heqv : TopologicalSpace.HilbertCube ≃ scaledHilbertCube :=
    { toFun := toScaledCube
      invFun := ofScaledCube
      left_inv := fun a ↦ by
        ext n
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        change ((n : ℝ) + 1) * ((a n : ℝ) / ((n : ℝ) + 1)) = (a n : ℝ)
        exact mul_div_cancel₀ _ hpos.ne'
      right_inv := fun x ↦ by
        apply Subtype.ext; ext n
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        change (((n : ℝ) + 1) * x.1 n) / ((n : ℝ) + 1) = x.1 n
        exact mul_div_cancel_left₀ _ hpos.ne' }
  have hcont : Continuous heqv := Continuous.subtype_mk continuous_toScaledCubeLp _
  let e : TopologicalSpace.HilbertCube ≃ₜ scaledHilbertCube :=
    Continuous.homeoOfEquivCompactToT2 (f := heqv) hcont
  have _ : CompactSpace scaledHilbertCube := e.compactSpace
  have hcomp : IsCompact scaledHilbertCube := isCompact_iff_compactSpace.mpr inferInstance
  have _ : CT4Space scaledHilbertCube :=
    ct4Space_of_compact_convex_hilbert hcomp convex_scaledHilbertCube
  exact ct4Space_of_homeomorph e.symm

end Cubes

/-! ### Unit Spheres (`sphere`) -/

section Spheres

/-- Example `sphere` (CP part): the $n$-dimensional unit sphere $\mathbb{S}^n \subseteq
\mathbb{R}^{n+1}$ has the closure property. -/
theorem hasClosureProperty_sphere (n : ℕ) :
    HasClosureProperty (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let S := Metric.sphere (0 : E) 1
  have _ : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  rw [hasClosureProperty_iff]
  intro p
  refine Set.Subset.antisymm
    (closure_minimal (fun x (hx : Metric.infDist x (p.1.2 : Set S) <
        Metric.infDist x (p.1.1 : Set S)) ↦ le_of_lt hx)
      (isClosed_le (Metric.continuous_infDist_pt _) (Metric.continuous_infDist_pt _))) ?_
  intro x hx
  rcases lt_or_eq_of_le (show Metric.infDist x (p.1.2 : Set S) ≤
      Metric.infDist x (p.1.1 : Set S) from hx) with hlt | heq
  · exact subset_closure hlt
  · set r : ℝ := Metric.infDist x (p.1.2 : Set S)
    have hr_pos : 0 < r := by
      by_contra hle; push Not at hle
      have hzB : Metric.infDist x (p.1.2 : Set S) = 0 := le_antisymm hle Metric.infDist_nonneg
      exact Set.disjoint_left.mp (mem_t4Pairs_iff.mp p.2)
        ((p.1.1.isClosed.mem_iff_infDist_zero p.1.1.nonempty).mpr (heq.symm.trans hzB))
        ((p.1.2.isClosed.mem_iff_infDist_zero p.1.2.nonempty).mpr hzB)
    obtain ⟨b, hbB, hxb⟩ := p.1.2.isClosed.isCompact.exists_infDist_eq_dist p.1.2.nonempty x
    have hnorm_mem : ∀ z : S, ‖(z : E)‖ = 1 := fun z ↦ mem_sphere_zero_iff_norm.mp z.2
    have hdist_le_two : ∀ u v : S, dist u v ≤ 2 := fun u v ↦ by
      rw [Subtype.dist_eq, dist_eq_norm]
      calc ‖(u : E) - (v : E)‖ ≤ ‖(u : E)‖ + ‖(v : E)‖ := norm_sub_le _ _
        _ = 2 := by rw [hnorm_mem u, hnorm_mem v]; norm_num
    have hneg_of_dist_two : ∀ u v : S, dist u v = 2 → (v : E) = -(u : E) := fun u v huv ↦ by
      have hsub : ‖(u : E) - (v : E)‖ ^ 2 = 4 := by
        have h := congrArg (· ^ 2) huv
        simp only [Subtype.dist_eq, dist_eq_norm] at h
        norm_num at h
        exact h
      have hadd : ‖(u : E) + (v : E)‖ ^ 2 = 0 := by
        have h1 : ‖(u : E) + (v : E)‖ ^ 2 =
            ‖(u : E)‖ ^ 2 + 2 * inner ℝ (u : E) (v : E) + ‖(v : E)‖ ^ 2 := norm_add_sq_real _ _
        have h2 : ‖(u : E) - (v : E)‖ ^ 2 =
            ‖(u : E)‖ ^ 2 - 2 * inner ℝ (u : E) (v : E) + ‖(v : E)‖ ^ 2 := norm_sub_sq_real _ _
        rw [hnorm_mem u, hnorm_mem v] at h1 h2
        linarith
      exact eq_neg_of_add_eq_zero_right (norm_eq_zero.mp (sq_eq_zero_iff.mp hadd))
    have hr_lt_two : r < 2 := by
      have hr_le : r ≤ 2 := calc
        r = dist x b := hxb
        _ ≤ 2 := hdist_le_two x b
      refine lt_of_le_of_ne hr_le fun hr2 ↦ ?_
      obtain ⟨a, haA⟩ := p.1.1.nonempty
      have hxa2 : dist x a = 2 := le_antisymm (hdist_le_two x a)
        (hr2 ▸ heq.symm ▸ Metric.infDist_le_dist_of_mem haA)
      have ha_eq_b : a = b := Subtype.ext
        ((hneg_of_dist_two x a hxa2).trans (hneg_of_dist_two x b (hxb.symm.trans hr2)).symm)
      exact Set.disjoint_left.mp (mem_t4Pairs_iff.mp p.2) haA (ha_eq_b ▸ hbB)
    rw [Metric.mem_closure_iff]
    intro δ hδ
    set ε : ℝ := min (δ / 2) (min (r / 2) (1 / 2))
    have hε_pos : 0 < ε := lt_min (half_pos hδ) (lt_min (half_pos hr_pos) (by norm_num))
    have hε_lt_δ : ε < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hε_lt_r : ε < r := (min_le_right _ _).trans_lt
      ((min_le_left _ _).trans_lt (half_lt_self hr_pos))
    have hε_le_half : ε ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
    let c : ℝ := 1 - r ^ 2 / 2
    have hr2 : r ^ 2 < 4 := by nlinarith only [hr_pos, hr_lt_two]
    have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr_pos
    have hc_sq : c ^ 2 < 1 := by dsimp only [c]; nlinarith only [hr2_pos, hr2]
    let s : ℝ := Real.sqrt (1 - c ^ 2)
    have hs_sq : s ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by linarith only [hc_sq])
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith only [hc_sq])
    have hinner_xb : inner ℝ (x : E) (b : E) = c := by
      have hsq : ‖(x : E) - (b : E)‖ ^ 2 = r ^ 2 := by
        simpa only [Subtype.dist_eq, dist_eq_norm] using congrArg (· ^ 2) hxb.symm
      rw [norm_sub_sq_real, hnorm_mem x, hnorm_mem b] at hsq
      dsimp only [c]; linarith only [hsq]
    let e₁ : E := (1 / s) • ((b : E) - c • (x : E))
    have hinner_e1_x : inner ℝ e₁ (x : E) = 0 := by
      simp only [e₁, real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq,
        hnorm_mem x]
      rw [real_inner_comm (x : E) (b : E), hinner_xb]
      ring
    have hnorm_e1 : ‖e₁‖ = 1 := by
      have hsq : ‖e₁‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [e₁, real_inner_smul_left, real_inner_smul_right, inner_sub_left,
          inner_sub_right]
        rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hnorm_mem b, hnorm_mem x,
          hinner_xb, real_inner_comm (x : E) (b : E), hinner_xb]
        have hne : s ≠ 0 := hs_pos.ne'
        field_simp
        nlinarith only [hs_sq]
      nlinarith only [hsq, norm_nonneg e₁]
    have hb_eq : (b : E) = s • e₁ + c • (x : E) := by
      dsimp only [e₁]
      rw [smul_smul, mul_one_div_cancel hs_pos.ne', one_smul, sub_add_cancel]
    let u : ℝ := 1 - ε ^ 2 / 2
    let v : ℝ := Real.sqrt (1 - u ^ 2)
    have hu_gt_c : c < u := by dsimp only [c, u]; nlinarith only [hε_pos, hε_lt_r]
    have hu_pos : 0 < u := by dsimp only [u]; nlinarith only [hε_pos, hε_le_half]
    have hu_lt_one : u < 1 := by dsimp only [u]; nlinarith only [hε_pos]
    have hv_sq : v ^ 2 = 1 - u ^ 2 := Real.sq_sqrt (by nlinarith only [hu_pos, hu_lt_one])
    have hv_pos : 0 < v := Real.sqrt_pos.mpr (by nlinarith only [hu_pos, hu_lt_one])
    let yE : E := v • e₁ + u • (x : E)
    have hy_norm : ‖yE‖ = 1 := by
      have hsq : ‖yE‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [yE, inner_add_left, inner_add_right, real_inner_smul_left,
          real_inner_smul_right]
        rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hnorm_e1, hnorm_mem x,
          hinner_e1_x, real_inner_comm e₁ (x : E), hinner_e1_x]
        nlinarith only [hv_sq]
      nlinarith only [hsq, norm_nonneg yE]
    let y : S := ⟨yE, mem_sphere_zero_iff_norm.mpr hy_norm⟩
    have hxy_dist : dist x y = ε := by
      have hinner_xy : inner ℝ (x : E) yE = u := by
        simp only [yE, inner_add_right, real_inner_smul_right]
        rw [real_inner_self_eq_norm_sq, hnorm_mem x, real_inner_comm e₁ (x : E), hinner_e1_x]
        ring
      have hsq : ‖(x : E) - yE‖ ^ 2 = ε ^ 2 := by
        rw [norm_sub_sq_real, hnorm_mem x, hy_norm, hinner_xy]
        dsimp only [u]; ring
      rw [Subtype.dist_eq, dist_eq_norm]
      nlinarith only [hsq, norm_nonneg ((x : E) - yE), hε_pos]
    have hyb_sq : dist y b ^ 2 = 2 - 2 * (v * s + u * c) := by
      have hinner_yb : inner ℝ yE (b : E) = v * s + u * c := by
        rw [hb_eq]
        simp only [yE, inner_add_left, inner_add_right, real_inner_smul_left,
          real_inner_smul_right]
        rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hnorm_e1, hnorm_mem x,
          hinner_e1_x, real_inner_comm e₁ (x : E), hinner_e1_x]
        ring
      rw [Subtype.dist_eq, dist_eq_norm, norm_sub_sq_real, hy_norm, hnorm_mem b, hinner_yb]
      ring
    have hus_gt_cv : 0 < u * s - c * v := by
      by_cases hc0 : c ≤ 0
      · nlinarith only [hu_pos, hs_pos, hc0, hv_pos]
      · have hc_pos : 0 < c := lt_of_not_ge hc0
        have hv2 : v ^ 2 < s ^ 2 := by
          rw [hv_sq, hs_sq]
          nlinarith only [hu_gt_c, hc_pos, hu_lt_one]
        have hv_lt_s : v < s := lt_of_pow_lt_pow_left₀ 2 hs_pos.le hv2
        nlinarith only [hu_gt_c, hs_pos, hv_lt_s, hc_pos, hv_pos]
    have hgtA : ∀ a ∈ (p.1.1 : Set S), dist y b < dist y a := by
      intro a haA
      let a₁ : ℝ := inner ℝ (a : E) e₁
      let aₚ : ℝ := inner ℝ (a : E) (x : E)
      have hap_le : aₚ ≤ c := by
        have hxa : r ≤ dist x a := heq.symm ▸ Metric.infDist_le_dist_of_mem haA
        have hsq : r ^ 2 ≤ ‖(x : E) - (a : E)‖ ^ 2 := by
          simpa only [Subtype.dist_eq, dist_eq_norm] using
            pow_le_pow_left₀ hr_pos.le hxa 2
        rw [norm_sub_sq_real, hnorm_mem x, hnorm_mem a, real_inner_comm (a : E) (x : E)] at hsq
        dsimp only [c, aₚ]; linarith only [hsq]
      have hab_ne : a ≠ b := fun h ↦ Set.disjoint_left.mp (mem_t4Pairs_iff.mp p.2) haA (h ▸ hbB)
      have hinner_ab : inner ℝ (a : E) (b : E) = s * a₁ + c * aₚ := by
        rw [hb_eq]
        simp only [inner_add_right, real_inner_smul_right, a₁, aₚ]
      have hab_pos : 0 < 1 - (s * a₁ + c * aₚ) := by
        have hpos : 0 < ‖(a : E) - (b : E)‖ ^ 2 :=
          sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hab_ne)))
        rw [norm_sub_sq_real, hnorm_mem a, hnorm_mem b, hinner_ab] at hpos
        linarith only [hpos]
      have hya_sq : dist y a ^ 2 = 2 - 2 * (v * a₁ + u * aₚ) := by
        have hinner_ya : inner ℝ yE (a : E) = v * a₁ + u * aₚ := by
          simp only [yE, inner_add_left, real_inner_smul_left]
          rw [real_inner_comm (a : E) e₁, real_inner_comm (a : E) (x : E)]
        rw [Subtype.dist_eq, dist_eq_norm, norm_sub_sq_real, hy_norm, hnorm_mem a, hinner_ya]
        ring
      have hid : v * (s - a₁) + u * (c - aₚ) =
          (v / s) * (1 - (s * a₁ + c * aₚ)) + (u - (c / s) * v) * (c - aₚ) := by
        have hsne : s ≠ 0 := hs_pos.ne'
        have hsc : s ^ 2 + c ^ 2 = 1 := by linarith only [hs_sq]
        field_simp
        rw [← hsc]
        ring
      have hpos_t1 : 0 < (v / s) * (1 - (s * a₁ + c * aₚ)) :=
        mul_pos (div_pos hv_pos hs_pos) hab_pos
      have hnonneg_t2 : 0 ≤ (u - (c / s) * v) * (c - aₚ) := by
        have h1 : 0 < u - (c / s) * v := by
          rw [show u - (c / s) * v = (u * s - c * v) / s by have := hs_pos.ne'; field_simp]
          exact div_pos hus_gt_cv hs_pos
        exact mul_nonneg h1.le (sub_nonneg.mpr hap_le)
      have hsq_lt : dist y b ^ 2 < dist y a ^ 2 := by
        rw [hyb_sq, hya_sq]
        linarith only [hid, hpos_t1, hnonneg_t2]
      exact lt_of_pow_lt_pow_left₀ 2 dist_nonneg hsq_lt
    obtain ⟨a₀, ha₀A, hya₀⟩ := p.1.1.isClosed.isCompact.exists_infDist_eq_dist p.1.1.nonempty y
    refine ⟨y, ?_, ?_⟩
    · exact (Metric.infDist_le_dist_of_mem hbB).trans_lt (hya₀ ▸ hgtA a₀ ha₀A)
    · exact hxy_dist.trans_lt hε_lt_δ

/-- Example `sphere` ($CT_4$ part): for every $n \in \mathbb{N}$, the unit sphere
$\mathbb{S}^n \subseteq \mathbb{R}^{n+1}$ is $CT_4$. -/
theorem ct4Space_sphere (n : ℕ) :
    CT4Space (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
  have _ : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  exact ct4Space_of_compact_metric_hasClosureProperty (hasClosureProperty_sphere n)

end Spheres

/-! ### Cantor Space (`Cantor-space`) and Compact $0$-Dimensional Metric Spaces (`0-dim-CT4`) -/

section CantorAndZeroDim

/-- The Cantor sequence space $\{0, 1\}^{\mathbb{N}}$ equipped with the $3^{-(n+1)}$ metric. -/
@[ext]
structure CantorSeq where
  /-- Underlying binary sequence. -/
  seq : ℕ → Bool

private noncomputable def cantorTerm (x y : CantorSeq) (n : ℕ) : ℝ :=
  if x.seq n = y.seq n then 0 else (1 / 3 : ℝ) ^ (n + 1)

private lemma summable_one_third_succ : Summable (fun n : ℕ ↦ (1 / 3 : ℝ) ^ (n + 1)) :=
  (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (by positivity) (by norm_num))

private lemma summable_cantorTerm (x y : CantorSeq) : Summable (cantorTerm x y) := by
  refine summable_one_third_succ.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
  · dsimp only [cantorTerm]; split_ifs <;> positivity
  · dsimp only [cantorTerm]; split_ifs <;> first | positivity | exact le_rfl

noncomputable instance : MetricSpace CantorSeq where
  dist x y := ∑' n : ℕ, if x.seq n = y.seq n then 0 else (1 / 3 : ℝ) ^ (n + 1)
  dist_self x := by simp
  dist_comm x y := by
    refine tsum_congr fun n ↦ ?_
    simp [eq_comm]
  dist_triangle x y z := by
    change ∑' n : ℕ, cantorTerm x z n ≤
      (∑' n : ℕ, cantorTerm x y n) + ∑' n : ℕ, cantorTerm y z n
    rw [← (summable_cantorTerm x y).tsum_add (summable_cantorTerm y z)]
    refine (summable_cantorTerm x z).tsum_le_tsum (fun n ↦ ?_)
      ((summable_cantorTerm x y).add (summable_cantorTerm y z))
    dsimp only [cantorTerm]
    cases x.seq n <;> cases y.seq n <;> cases z.seq n <;> simp
  eq_of_dist_eq_zero {x y} h := by
    change ∑' n : ℕ, cantorTerm x y n = 0 at h
    by_contra hne
    have hex : ∃ n : ℕ, x.seq n ≠ y.seq n := by
      by_contra hall
      push Not at hall
      exact hne (CantorSeq.ext (funext hall))
    obtain ⟨n, hn⟩ := hex
    have hle : cantorTerm x y n ≤ ∑' k : ℕ, cantorTerm x y k :=
      (summable_cantorTerm x y).le_tsum n fun _ _ ↦ by
        dsimp only [cantorTerm]; split_ifs <;> positivity
    have hpos : 0 < cantorTerm x y n := by
      dsimp only [cantorTerm]
      rw [ite_eq_right hn]
      positivity
    linarith only [hle, hpos, h]

/-- Distance formula on `CantorSeq`: $d(x, y) = \sum_{n=0}^{\infty} \mathbf{1}_{x_n \neq y_n}
3^{-(n+1)}$. -/
theorem dist_cantorSeq (x y : CantorSeq) :
    dist x y = ∑' n : ℕ, if x.seq n = y.seq n then 0 else (1 / 3 : ℝ) ^ (n + 1) := by
  rfl

private lemma tsum_one_third_tail (N : ℕ) :
    ∑' k : ℕ, (1 / 3 : ℝ) ^ (N + k + 1) = (1 / 2 : ℝ) * (1 / 3 : ℝ) ^ N := by
  have hgeom : ∑' k : ℕ, (1 / 3 : ℝ) ^ k = 3 / 2 := by
    rw [tsum_geometric_of_lt_one (by positivity) (by norm_num)]
    norm_num
  have hmul : (fun k : ℕ ↦ (1 / 3 : ℝ) ^ (N + k + 1)) =
      fun k ↦ (1 / 3 : ℝ) ^ (N + 1) * (1 / 3 : ℝ) ^ k := by
    ext k; rw [← pow_add]; congr 1; omega
  rw [hmul, tsum_mul_left, hgeom, pow_succ]
  ring

private lemma continuous_cantorSeq_mk : Continuous CantorSeq.mk := by
  rw [continuous_iff_continuousAt]
  intro a
  rw [Metric.continuousAt_iff']
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (show (1 / 3 : ℝ) < 1 by norm_num)
  have hnhds : ∀ᶠ b in 𝓝 a, ∀ n ∈ Finset.range N, b n = a n :=
    (Filter.eventually_all_finite (Finset.range N).finite_toSet).mpr fun n _ ↦
      (continuous_apply n).continuousAt.preimage_mem_nhds
        ((isOpen_discrete {a n}).mem_nhds rfl)
  refine hnhds.mono fun b hb ↦ ?_
  have hsplit : ∑ n ∈ Finset.range N, cantorTerm ⟨b⟩ ⟨a⟩ n +
      ∑' k : ℕ, cantorTerm ⟨b⟩ ⟨a⟩ (k + N) = dist (CantorSeq.mk b) (CantorSeq.mk a) := by
    have h := (summable_cantorTerm ⟨b⟩ ⟨a⟩).sum_add_tsum_nat_add N
    rw [h]
    exact (dist_cantorSeq ⟨b⟩ ⟨a⟩).symm
  have hzero : ∑ n ∈ Finset.range N, cantorTerm ⟨b⟩ ⟨a⟩ n = 0 :=
    Finset.sum_eq_zero fun n hn ↦ by simp [cantorTerm, hb n hn]
  have hle : ∑' k : ℕ, cantorTerm ⟨b⟩ ⟨a⟩ (k + N) ≤
      ∑' k : ℕ, (1 / 3 : ℝ) ^ (N + k + 1) := by
    have hsum_tail : Summable (fun k : ℕ ↦ (1 / 3 : ℝ) ^ (N + k + 1)) := by
      refine ((summable_nat_add_iff N).mpr summable_one_third_succ).congr fun k ↦ ?_
      congr 1; omega
    refine ((summable_cantorTerm ⟨b⟩ ⟨a⟩).comp_injective
      (add_left_injective N)).tsum_le_tsum (fun k ↦ ?_) hsum_tail
    change cantorTerm ⟨b⟩ ⟨a⟩ (k + N) ≤ (1 / 3 : ℝ) ^ (N + k + 1)
    dsimp only [cantorTerm]
    split_ifs
    · positivity
    · exact le_of_eq (by congr 1; omega)
  have hdist_le : dist (CantorSeq.mk b) (CantorSeq.mk a) ≤ (1 / 2 : ℝ) * (1 / 3 : ℝ) ^ N := by
    rw [← hsplit, hzero, zero_add]
    exact hle.trans_eq (tsum_one_third_tail N)
  have hpow_pos : (0 : ℝ) < (1 / 3 : ℝ) ^ N := by positivity
  nlinarith only [hdist_le, hpow_pos, hN]

/-- Canonical homeomorphism `CantorSeq ≃ₜ (ℕ → Bool)`. -/
noncomputable def cantorSeqHomeomorph : CantorSeq ≃ₜ (ℕ → Bool) where
  toFun := CantorSeq.seq
  invFun := CantorSeq.mk
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    let e : (ℕ → Bool) ≃ CantorSeq :=
      { toFun := CantorSeq.mk
        invFun := CantorSeq.seq
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    (Continuous.homeoOfEquivCompactToT2 (f := e) continuous_cantorSeq_mk).symm.continuous
  continuous_invFun := continuous_cantorSeq_mk

@[simp]
theorem cantorSeqHomeomorph_apply (x : CantorSeq) :
    cantorSeqHomeomorph x = x.seq := by
  rfl

@[simp]
theorem cantorSeqHomeomorph_symm_apply (b : ℕ → Bool) :
    cantorSeqHomeomorph.symm b = ⟨b⟩ := by
  rfl

private lemma cantorSeq_dist_lt_of_first_diff {a x y : CantorSeq} {N : ℕ}
    (hmin : ∀ n < N, x.seq n = y.seq n) (hax : a.seq N = x.seq N) (hay : a.seq N ≠ y.seq N) :
    dist a x < dist a y := by
  have hsx := (summable_cantorTerm a x).sum_add_tsum_nat_add (N + 1)
  have hsy := (summable_cantorTerm a y).sum_add_tsum_nat_add (N + 1)
  have hcongr : ∑ n ∈ Finset.range N, cantorTerm a y n =
      ∑ n ∈ Finset.range N, cantorTerm a x n :=
    Finset.sum_congr rfl fun n hn ↦ by simp [cantorTerm, hmin n (Finset.mem_range.mp hn)]
  have hprefix : ∑ n ∈ Finset.range (N + 1), cantorTerm a y n -
      ∑ n ∈ Finset.range (N + 1), cantorTerm a x n = (1 / 3 : ℝ) ^ (N + 1) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, hcongr]
    dsimp only [cantorTerm]
    rw [ite_eq_left hax, ite_eq_right hay]
    ring
  have htail_x : ∑' k : ℕ, cantorTerm a x (k + (N + 1)) ≤
      (1 / 2 : ℝ) * (1 / 3 : ℝ) ^ (N + 1) := by
    have hsum_tail : Summable (fun k : ℕ ↦ (1 / 3 : ℝ) ^ (N + 1 + k + 1)) := by
      refine ((summable_nat_add_iff (N + 1)).mpr summable_one_third_succ).congr fun k ↦ ?_
      congr 1; omega
    have hle := ((summable_cantorTerm a x).comp_injective
      (add_left_injective (N + 1))).tsum_le_tsum
      (fun k ↦ by
        change cantorTerm a x (k + (N + 1)) ≤ (1 / 3 : ℝ) ^ (N + 1 + k + 1)
        dsimp only [cantorTerm]
        split_ifs
        · positivity
        · exact le_of_eq (by congr 1; omega))
      hsum_tail
    exact hle.trans_eq (tsum_one_third_tail (N + 1))
  have htail_y : 0 ≤ ∑' k : ℕ, cantorTerm a y (k + (N + 1)) :=
    tsum_nonneg fun k ↦ by dsimp only [cantorTerm]; split_ifs <;> positivity
  have hdx : dist a x = ∑ n ∈ Finset.range (N + 1), cantorTerm a x n +
      ∑' k : ℕ, cantorTerm a x (k + (N + 1)) := by
    rw [dist_cantorSeq]; exact hsx.symm
  have hdy : dist a y = ∑ n ∈ Finset.range (N + 1), cantorTerm a y n +
      ∑' k : ℕ, cantorTerm a y (k + (N + 1)) := by
    rw [dist_cantorSeq]; exact hsy.symm
  have hpos : (0 : ℝ) < (1 / 3 : ℝ) ^ (N + 1) := by positivity
  linarith only [hdx, hdy, hprefix, htail_x, htail_y, hpos]

/-- Distinct points in `CantorSeq` have distinct distances from any base point $a$. -/
theorem cantorSeq_dist_ne_of_ne (a x y : CantorSeq) (hxy : x ≠ y) :
    dist a x ≠ dist a y := by
  classical
  have hex : ∃ n : ℕ, x.seq n ≠ y.seq n := by
    by_contra hall
    push Not at hall
    exact hxy (CantorSeq.ext (funext hall))
  let N : ℕ := Nat.find hex
  have hmin : ∀ n < N, x.seq n = y.seq n := fun n hn ↦ by
    by_contra hne
    exact Nat.find_min hex hn hne
  have hspec : x.seq N ≠ y.seq N := Nat.find_spec hex
  rcases eq_or_ne (a.seq N) (x.seq N) with hax | hax
  · exact ne_of_lt (cantorSeq_dist_lt_of_first_diff hmin hax (hax ▸ hspec))
  · have hay : a.seq N = y.seq N := by
      cases hx : x.seq N <;> cases hy : y.seq N <;> cases ha : a.seq N <;> simp_all
    exact (ne_of_lt (cantorSeq_dist_lt_of_first_diff (fun n hn ↦ (hmin n hn).symm) hay
      (hay ▸ hspec.symm))).symm

/-- Every compact subset of `CantorSeq` has the closure property. -/
theorem hasClosureProperty_compact_cantorSeq {K : Set CantorSeq} (hK : IsCompact K) :
    HasClosureProperty K := by
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  rw [hasClosureProperty_iff]
  intro p
  have hset :
      {x : K | Metric.infDist x (p.1.2 : Set K) < Metric.infDist x (p.1.1 : Set K)} =
      {x : K | Metric.infDist x (p.1.2 : Set K) ≤ Metric.infDist x (p.1.1 : Set K)} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    refine ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle fun heq ↦ ?_⟩
    obtain ⟨a, ha, hxa⟩ := p.1.1.isClosed.isCompact.exists_infDist_eq_dist p.1.1.nonempty x
    obtain ⟨b, hb, hxb⟩ := p.1.2.isClosed.isCompact.exists_infDist_eq_dist p.1.2.nonempty x
    have hab : b ≠ a := fun h ↦ Set.disjoint_left.mp (mem_t4Pairs_iff.mp p.2) ha (h ▸ hb)
    have hdist_eq : dist x.1 b.1 = dist x.1 a.1 := by
      simpa only [Subtype.dist_eq] using hxb.symm.trans (heq.trans hxa)
    exact cantorSeq_dist_ne_of_ne x.1 b.1 a.1 (Subtype.coe_ne_coe.mpr hab) hdist_eq
  rw [hset]
  exact (isClosed_le (Metric.continuous_infDist_pt _) (Metric.continuous_infDist_pt _)).closure_eq

/-- Example `Cantor-space`: the Cantor space `ℕ → Bool` is $CT_4$. -/
theorem ct4Space_nat_bool : CT4Space (ℕ → Bool) := by
  have _ : CompactSpace CantorSeq := cantorSeqHomeomorph.symm.compactSpace
  have _ : CompactSpace (Set.univ : Set CantorSeq) :=
    isCompact_iff_compactSpace.mp isCompact_univ
  have hcp : HasClosureProperty (Set.univ : Set CantorSeq) :=
    hasClosureProperty_compact_cantorSeq isCompact_univ
  have _ : CT4Space (Set.univ : Set CantorSeq) :=
    ct4Space_of_compact_metric_hasClosureProperty hcp
  exact ct4Space_of_homeomorph ((Homeomorph.Set.univ CantorSeq).trans cantorSeqHomeomorph)

/-- Example `Cantor-space`: the ternary Cantor set `cantorSet` is $CT_4$. -/
theorem ct4Space_cantorSet : CT4Space cantorSet := by
  have _ : CT4Space (ℕ → Bool) := ct4Space_nat_bool
  exact ct4Space_of_homeomorph cantorSetHomeomorphNatToBool.symm

/-- Theorem `0-dim-CT4`: every compact $0$-dimensional metric space is $CT_4$. -/
theorem ct4Space_of_compact_zeroDimensional_metric {X : Type*} [MetricSpace X] [CompactSpace X]
    [ZeroDimensionalSpace X] : CT4Space X := by
  classical
  have _ : Countable (Clopens X) :=
    TopologicalSpace.countable_clopens_of_compact_secondCountable X
  have _ : Nonempty (Clopens X) := ⟨⊤⟩
  obtain ⟨g, hg⟩ := exists_surjective_nat (Clopens X)
  let f : X → CantorSeq := fun x ↦ ⟨fun n ↦ decide (x ∈ (g n : Set X))⟩
  have hf_cont : Continuous f := by
    refine cantorSeqHomeomorph.isEmbedding.continuous_iff.mpr ?_
    refine continuous_pi fun n ↦ continuous_discrete_rng.mpr fun b ↦ ?_
    cases b
    · convert (g n).isClopen.isClosed.isOpen_compl using 1
      ext x; simp [f]
    · convert (g n).isClopen.isOpen using 1
      ext x; simp [f]
  have hf_inj : Injective f := by
    intro x y hxy
    by_contra hne
    obtain ⟨C, hC, hxC, hCsub⟩ := exists_isClopen_mem_of_isOpen isClosed_singleton.isOpen_compl
      (show x ∈ ({y} : Set X)ᶜ from hne)
    obtain ⟨n, hn⟩ := hg ⟨C, hC⟩
    have hx_mem : x ∈ (g n : Set X) := by simpa [hn] using hxC
    have hy_not : y ∉ (g n : Set X) := fun hy ↦ hCsub (by simpa [hn] using hy) rfl
    have heq := congrArg (fun z : CantorSeq ↦ z.seq n) hxy
    simp [f, hx_mem, hy_not] at heq
  let fRange : X → Set.range f := Set.rangeFactorization f
  have hbij : Bijective fRange := ⟨fun x y h ↦ hf_inj (congrArg Subtype.val h),
    Set.rangeFactorization_surjective⟩
  have hfRange_cont : Continuous fRange := Continuous.subtype_mk hf_cont _
  let e : X ≃ₜ Set.range f :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective fRange hbij) hfRange_cont
  have _ : CompactSpace (Set.range f) := e.compactSpace
  have hcp : HasClosureProperty (Set.range f) :=
    hasClosureProperty_compact_cantorSeq (isCompact_range hf_cont)
  have _ : CT4Space (Set.range f) := ct4Space_of_compact_metric_hasClosureProperty hcp
  exact ct4Space_of_homeomorph e.symm

end CantorAndZeroDim

end Papers.arxiv_2608_13086
