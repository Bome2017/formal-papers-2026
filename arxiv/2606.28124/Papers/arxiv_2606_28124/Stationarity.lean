module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Morteza Kimiaei, Shima Shabani, Michael
   Breuss, "Reservoir Zero-Coordinatewise Projected Subspace Search for Minimization Over Sparse
   Symmetric Sets in Machine Learning", arXiv:2606.28124, https://arxiv.org/abs/2606.28124.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Papers.arxiv_2606_28124.SymmetricSets

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Basic

/-!
# Basic Feasibility, ZCW Stationarity, and Uniform Local Descent

Formalization of basic feasibility, Zero-Coordinatewise (ZCW) super supports, ZCW stationarity,
and deterministic descent properties (`arXiv:2606.28124`, Sections 2.2, 4.1.2, 4.1.4, and 4.1.5):

1. **Basic feasibility and restricted optimality**: `IsBasicFeasible` (first-order variational
   inequality / projected-gradient fixed-point stationarity on every super support of cardinality
   `s`, equivalently normal-cone inclusion on `restrictedSet C L`, reducing to `activeSupport x`
   under `IsFullSupport s x`).
2. **ZCW super supports and ZCW stationarity (`sec:StatConcept`)**: `leastActiveIndices` (`Q(x)`),
   `IsZCWExchangeIndices` (`q* ∈ argmin_{Q(x)} bfsScore`, `j* ∈ argmin_{I₀(x)} (-bfsScore)`),
   `IsZCWSuperSupport` (`T* = (S^π_{[k, n]} ∪ I₁(x) ∪ {j*}) \ {q*}` with `k < n` and `|T*| = s`),
   and `IsZCWPoint` (basic feasibility together with optimality over every ZCW super-support
   subproblem `liftedFixedSupport C T*`).
3. **Global minimizers and ZCW violation descent (`thm:locmin-ZCW`, `lem:activation-to-swap`,
   `lem:uniform-descent`)**:
   - Global minimizers of `f` on `C ∩ sparseSet n s` are ZCW stationary (`isZCWPoint_of_isMinOn`).
   - Repaired `lem:activation-to-swap` (`exists_zcwSuperSupport_descent_of_isBasicFeasible`): under
     basic feasibility (which the paper assumes throughout Section 2.2), a violation of ZCW
     stationarity yields a ZCW super support `T*` and `δ > 0` with strictly lower restricted
     minimum `≤ f x* - δ`. Without basic feasibility, the unguarded lemma fails on smooth
     quadratics such as `f(x) = (x₀ - 1)² + x₁²` on `ℝ²` with `s = 1` at `x* = (3/2, 0)`.
   - Uniform neighborhood persistence of restricted suboptimality (`uniform_descent_on_support`).

## Main declarations

- `Papers.arxiv_2606_28124.IsBasicFeasible`,
  `Papers.arxiv_2606_28124.isBasicFeasible_iff_forall_vi`,
  `Papers.arxiv_2606_28124.isBasicFeasible_iff_metricProj_eq`,
  `Papers.arxiv_2606_28124.isBasicFeasible_iff_normalCone`,
  `Papers.arxiv_2606_28124.isBasicFeasible_of_isMinOn_liftedFixedSupport`,
  `Papers.arxiv_2606_28124.isBasicFeasible_iff_unique_superSupport`.
- `Papers.arxiv_2606_28124.leastActiveIndices`,
  `Papers.arxiv_2606_28124.IsZCWExchangeIndices`,
  `Papers.arxiv_2606_28124.sortedTailSet`,
  `Papers.arxiv_2606_28124.IsZCWSortingPerm`,
  `Papers.arxiv_2606_28124.IsZCWSuperSupport`,
  `Papers.arxiv_2606_28124.isZCWSuperSupport_iff_exists_le`,
  `Papers.arxiv_2606_28124.exists_isZCWSuperSupport`,
  `Papers.arxiv_2606_28124.IsZCWPoint`,
  `Papers.arxiv_2606_28124.isBasicFeasible_of_isZCWPoint`.
- `Papers.arxiv_2606_28124.isZCWPoint_of_isMinOn`,
  `Papers.arxiv_2606_28124.exists_zcwSuperSupport_descent_of_isBasicFeasible`,
  `Papers.arxiv_2606_28124.exists_zcwSuperSupport_sInf_le_of_isBasicFeasible`,
  `Papers.arxiv_2606_28124.uniform_descent_on_support`.

## Source correspondence

- Section 2.2, Eq. (7):
  `IsBasicFeasible`, `leastActiveIndices`, `IsZCWExchangeIndices`, `IsZCWSuperSupport`,
  `IsZCWPoint`.
- Theorem 1: `isZCWPoint_of_isMinOn`.
- Lemma 2, Eq. (36):
  `exists_zcwSuperSupport_descent_of_isBasicFeasible`.
- Lemma 5: `uniform_descent_on_support`.

## Formalization Notes

- Lemma 2 (`RZCW-PSS.tex` lines 1830–1894) omits `IsBasicFeasible` on
  `x*`, whereas Section 2.2 requires `x*` to be basic feasible for ZCW stationarity. Here
  `exists_zcwSuperSupport_descent_of_isBasicFeasible` supplies the repaired statement with
  `IsBasicFeasible`.
- Note that the source formula `(S^π_{[k,n]} ∪ I₁(x*) ∪ {j*}) \ {q*}` is expressed over 0-based
  indices `Fin n` via cutoff `k : ℕ` (`k < n`, corresponding to `k ∈ [n]`) and tail set
  `{i : Fin n | k ≤ i.1}` mapped by `π`.
-/

public section

namespace Papers.arxiv_2606_28124

open Filter Set
open scoped InnerProductSpace Topology

section BasicFeasibility

variable {n : ℕ}

/-- A feasible point `x ∈ C ∩ sparseSet n s` is **basic feasible** (`IsBasicFeasible`) when for
every super support `L : Finset (Fin n)` of cardinality `s` (`IsSuperSupport s x L`), the restricted
vector `x_L = restrictSupport L x` satisfies the first-order optimality condition
`⟪g_L, w - x_L⟫ ≥ 0` for all `w ∈ restrictedSet C L` (equivalently
`metricProj (restrictedSet C L) (x_L - g_L) = x_L`). -/
@[expose, nolint defsWithUnderscore]
def IsBasicFeasible (C : Set (EuclideanSpace ℝ (Fin n))) (s : ℕ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  x ∈ C ∩ sparseSet n s ∧
    ∀ L : Finset (Fin n), IsSuperSupport s x L →
      ∀ w ∈ restrictedSet C L,
        0 ≤ ⟪restrictSupport L (g x), w - restrictSupport L x⟫_ℝ

/-- Definitional unfolding of `IsBasicFeasible`. -/
theorem isBasicFeasible_def (C : Set (EuclideanSpace ℝ (Fin n))) (s : ℕ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    IsBasicFeasible C s g x =
      (x ∈ C ∩ sparseSet n s ∧
        ∀ L : Finset (Fin n), IsSuperSupport s x L →
          ∀ w ∈ restrictedSet C L,
            0 ≤ ⟪restrictSupport L (g x), w - restrictSupport L x⟫_ℝ) := rfl

/-- Membership / variational inequality characterization of `IsBasicFeasible`. -/
theorem isBasicFeasible_iff_forall_vi {C : Set (EuclideanSpace ℝ (Fin n))} {s : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} :
    IsBasicFeasible C s g x ↔
      x ∈ C ∩ sparseSet n s ∧
        ∀ L : Finset (Fin n), IsSuperSupport s x L →
          ∀ w ∈ restrictedSet C L,
            0 ≤ ⟪restrictSupport L (g x), w - restrictSupport L x⟫_ℝ :=
  Iff.rfl

/-- Fixed-point projected-gradient characterization of `IsBasicFeasible` on closed convex `C`,
for any positive step parameter `α > 0`:
`x_L = proj_{C_L}(x_L - α g_L(x))` for every super support `L`. -/
theorem isBasicFeasible_iff_metricProj_eq {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {s : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {α : ℝ} (hα : 0 < α) :
    IsBasicFeasible C s g x ↔
      x ∈ C ∩ sparseSet n s ∧
        ∀ L : Finset (Fin n), IsSuperSupport s x L →
          Optimization.metricProj (restrictedSet C L)
              (restrictSupport L x - α • restrictSupport L (g x)) =
            restrictSupport L x := by
  constructor
  · rintro ⟨hx, hvi⟩
    refine ⟨hx, fun L hL ↦ ?_⟩
    have hx_L : restrictSupport L x ∈ restrictedSet C L :=
      restrictSupport_mem_restrictedSet hx.1 (isSuperSupport_iff.mp hL).2
    have hproj := Optimization.eq_metricProj_iff ⟨_, hx_L⟩
      (isClosed_restrictedSet hC_closed L) (convex_restrictedSet hC_conv L)
      (x := restrictSupport L x - α • restrictSupport L (g x)) (p := restrictSupport L x)
    refine (hproj.mpr ⟨hx_L, fun y hy ↦ ?_⟩).symm
    have hstep := hvi L hL y hy
    rw [show restrictSupport L x - α • restrictSupport L (g x) - restrictSupport L x =
        -(α • restrictSupport L (g x)) by abel,
      inner_neg_left, real_inner_smul_left, neg_nonpos]
    exact mul_nonneg hα.le hstep
  · rintro ⟨hx, hfix⟩
    refine ⟨hx, fun L hL w hw ↦ ?_⟩
    have hx_L : restrictSupport L x ∈ restrictedSet C L :=
      restrictSupport_mem_restrictedSet hx.1 (isSuperSupport_iff.mp hL).2
    have hproj := (Optimization.eq_metricProj_iff ⟨_, hx_L⟩
      (isClosed_restrictedSet hC_closed L) (convex_restrictedSet hC_conv L)
      (x := restrictSupport L x - α • restrictSupport L (g x))
      (p := restrictSupport L x)).mp (hfix L hL).symm
    have hvi_y := hproj.2 w hw
    rw [show restrictSupport L x - α • restrictSupport L (g x) - restrictSupport L x =
        -(α • restrictSupport L (g x)) by abel,
      inner_neg_left, real_inner_smul_left, neg_nonpos] at hvi_y
    exact nonneg_of_mul_nonneg_right hvi_y hα

/-- Normal-cone characterization of `IsBasicFeasible`. -/
theorem isBasicFeasible_iff_normalCone {C : Set (EuclideanSpace ℝ (Fin n))} {s : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} :
    IsBasicFeasible C s g x ↔
      x ∈ C ∩ sparseSet n s ∧
        ∀ L : Finset (Fin n), IsSuperSupport s x L →
          -restrictSupport L (g x) ∈
            Optimization.normalCone (restrictedSet C L) (restrictSupport L x) := by
  constructor
  · rintro ⟨hx, hvi⟩
    refine ⟨hx, fun L hL ↦ Optimization.mem_normalCone_iff.mpr
      ⟨restrictSupport_mem_restrictedSet hx.1 (isSuperSupport_iff.mp hL).2, fun y hy ↦ ?_⟩⟩
    rw [inner_neg_left, neg_nonpos]
    exact hvi L hL y hy
  · rintro ⟨hx, hnc⟩
    refine ⟨hx, fun L hL w hw ↦ ?_⟩
    have h := (Optimization.mem_normalCone_iff.mp (hnc L hL)).2 w hw
    rwa [inner_neg_left, neg_nonpos] at h

/-- For a full-support vector `x` (`IsFullSupport s x`), basic feasibility reduces to the
variational inequality on the unique super support `activeSupport x`. -/
theorem isBasicFeasible_iff_unique_superSupport {C : Set (EuclideanSpace ℝ (Fin n))} {s : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hfull : IsFullSupport s x) :
    IsBasicFeasible C s g x ↔
      x ∈ C ∧
        ∀ w ∈ restrictedSet C (activeSupport x),
          0 ≤ ⟪restrictSupport (activeSupport x) (g x),
            w - restrictSupport (activeSupport x) x⟫_ℝ := by
  constructor
  · rintro ⟨hx, hvi⟩
    exact ⟨hx.1, hvi (activeSupport x) ((isSuperSupport_iff_eq_activeSupport hfull).mpr rfl)⟩
  · rintro ⟨hxC, hvi⟩
    refine ⟨⟨hxC, mem_sparseSet_iff.mpr (isFullSupport_iff.mp hfull).le⟩, fun L hL w hw ↦ ?_⟩
    obtain rfl := (isSuperSupport_iff_eq_activeSupport hfull).mp hL
    exact hvi w hw

/-- On a convex set `C`, any point `x ∈ C ∩ sparseSet n s` that minimizes `f` over every
lifted fixed-support feasible set `liftedFixedSupport C L` (with `IsSuperSupport s x L`) is basic
feasible with respect to `g x = ∇ f x`. -/
theorem isBasicFeasible_of_isMinOn_liftedFixedSupport {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC_conv : Convex ℝ C) {s : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ C ∩ sparseSet n s)
    (hf : ∀ L : Finset (Fin n), IsSuperSupport s x L →
      ∀ y ∈ liftedFixedSupport C L, f x ≤ f y)
    (hgrad : HasFDerivAt f (innerSL ℝ (g x)) x) :
    IsBasicFeasible C s g x := by
  refine ⟨hx, fun L hL w hw ↦ ?_⟩
  set z : EuclideanSpace ℝ (Fin n) := embedSupport L w
  have hz_mem : z ∈ liftedFixedSupport C L :=
    mem_liftedFixedSupport_iff.mpr
      ⟨mem_restrictedSet_iff.mp hw, activeSupport_embedSupport_subset L w⟩
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      f x ≤ f (x + t • (z - x)) := fun t ht ↦ by
    have hx_mem : x ∈ liftedFixedSupport C L :=
      mem_liftedFixedSupport_iff.mpr ⟨hx.1, (isSuperSupport_iff.mp hL).2⟩
    have hconv_L : Convex ℝ (liftedFixedSupport C L) := convex_liftedFixedSupport hC_conv L
    have hxt : x + t • (z - x) = (1 - t) • x + t • z := by
      rw [smul_sub, sub_smul, one_smul]; abel
    rw [hxt]
    exact hf L hL _ (hconv_L hx_mem hz_mem (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t))
  have hline : HasDerivAt (fun t : ℝ ↦ f (x + t • (z - x))) ⟪g x, z - x⟫_ℝ 0 := by
    have hp : HasDerivAt (fun t : ℝ ↦ x + t • (z - x)) (z - x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (z - x)).const_add x
    have hf0 : HasFDerivAt f (innerSL ℝ (g x)) (x + (0 : ℝ) • (z - x)) := by simpa using hgrad
    simpa [Function.comp_def, innerSL_apply_apply] using hf0.comp_hasDerivAt 0 hp
  have hslope_nn : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      0 ≤ (f (x + t • (z - x)) - f x) / t := fun t ht ↦
    div_nonneg (sub_nonneg.mpr (hseg t (Set.Ioo_subset_Icc_self ht))) ht.1.le
  have htend := (hasDerivAt_iff_tendsto_slope_zero.mp hline).mono_left
    (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi (0 : ℝ)) fun _ ht ↦ ne_of_gt (Set.mem_Ioi.mp ht))
  have hge : 0 ≤ ⟪g x, z - x⟫_ℝ := by
    refine ge_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    simpa [slope_def_field, div_eq_inv_mul] using hslope_nn t ht
  have hx_eq : embedSupport L (restrictSupport L x) = x :=
    embedSupport_restrictSupport_of_subset (isSuperSupport_iff.mp hL).2
  have hzx : z - x = embedSupport L (w - restrictSupport L x) := by
    rw [map_sub, hx_eq]
  rw [hzx, inner_eq_inner_restrictSupport] at hge
  exact hge

end BasicFeasibility

section ZCWStationarity

variable {n : ℕ}

/-- Least-magnitude active index set $Q(x) = \arg\min_{q \in I_1(x)} \mathbf{p}_q(x)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def leastActiveIndices (kind : SymmetryKind)
    (x : EuclideanSpace ℝ (Fin n)) : Finset (Fin n) :=
  (activeSupport x).filter fun q ↦
    ∀ r ∈ activeSupport x, symmMap kind x q ≤ symmMap kind x r

/-- Definitional unfolding of `leastActiveIndices`. -/
theorem leastActiveIndices_def (kind : SymmetryKind) (x : EuclideanSpace ℝ (Fin n)) :
    leastActiveIndices kind x =
      (activeSupport x).filter fun q ↦
        ∀ r ∈ activeSupport x, symmMap kind x q ≤ symmMap kind x r := rfl

/-- Membership characterization for `leastActiveIndices`. -/
@[simp, grind =]
theorem mem_leastActiveIndices_iff {kind : SymmetryKind} {x : EuclideanSpace ℝ (Fin n)}
    {q : Fin n} :
    q ∈ leastActiveIndices kind x ↔
      q ∈ activeSupport x ∧ ∀ r ∈ activeSupport x, symmMap kind x q ≤ symmMap kind x r := by
  simp [leastActiveIndices_def]

/-- When `activeSupport x` is nonempty, `leastActiveIndices kind x` is nonempty. -/
theorem leastActiveIndices_nonempty {kind : SymmetryKind} {x : EuclideanSpace ℝ (Fin n)}
    (hx : (activeSupport x).Nonempty) : (leastActiveIndices kind x).Nonempty := by
  obtain ⟨q, hq, hq_min⟩ := Finset.exists_mem_eq_inf' hx fun i ↦ symmMap kind x i
  refine ⟨q, mem_leastActiveIndices_iff.mpr ⟨hq, fun r hr ↦ ?_⟩⟩
  rw [← hq_min]
  exact Finset.inf'_le (fun i ↦ symmMap kind x i) hr

/-- Admissible departing/entering exchange indices $(q^\ast, j^\ast)$ at `x`:
- $q^\ast \in \arg\min_{q \in Q(x)} \mathbf{p}_q(-g(x))$ (`bfsScore kind g x q`);
- $j^\ast \in \arg\min_{j \in I_0(x)} \bigl(-\mathbf{p}_j(-g(x))\bigr)$, equivalently
  $j^\ast \in \arg\max_{j \in I_0(x)} \sigma_j(x)$. -/
@[expose, nolint defsWithUnderscore]
def IsZCWExchangeIndices (kind : SymmetryKind)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (qStar jStar : Fin n) : Prop :=
  qStar ∈ leastActiveIndices kind x ∧
    (∀ q ∈ leastActiveIndices kind x, bfsScore kind g x qStar ≤ bfsScore kind g x q) ∧
    jStar ∈ inactiveSupport x ∧
    (∀ j ∈ inactiveSupport x, bfsScore kind g x j ≤ bfsScore kind g x jStar)

/-- Definitional unfolding of `IsZCWExchangeIndices`. -/
theorem isZCWExchangeIndices_def (kind : SymmetryKind)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (qStar jStar : Fin n) :
    IsZCWExchangeIndices kind g x qStar jStar =
      (qStar ∈ leastActiveIndices kind x ∧
        (∀ q ∈ leastActiveIndices kind x, bfsScore kind g x qStar ≤ bfsScore kind g x q) ∧
        jStar ∈ inactiveSupport x ∧
        (∀ j ∈ inactiveSupport x, bfsScore kind g x j ≤ bfsScore kind g x jStar)) := rfl

/-- Simplification characterization of `IsZCWExchangeIndices`. -/
@[simp, grind =]
theorem isZCWExchangeIndices_iff {kind : SymmetryKind}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {qStar jStar : Fin n} :
    IsZCWExchangeIndices kind g x qStar jStar ↔
      qStar ∈ leastActiveIndices kind x ∧
        (∀ q ∈ leastActiveIndices kind x, bfsScore kind g x qStar ≤ bfsScore kind g x q) ∧
        jStar ∈ inactiveSupport x ∧
        (∀ j ∈ inactiveSupport x, bfsScore kind g x j ≤ bfsScore kind g x jStar) := Iff.rfl

/-- Existence of admissible ZCW exchange indices whenever both active and inactive supports are
nonempty (e.g. `0 < s < n` when `‖x‖₀ = s`). -/
theorem exists_isZCWExchangeIndices (kind : SymmetryKind)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {x : EuclideanSpace ℝ (Fin n)} (hact : (activeSupport x).Nonempty)
    (hinact : (inactiveSupport x).Nonempty) :
    ∃ qStar jStar, IsZCWExchangeIndices kind g x qStar jStar := by
  have hQne := leastActiveIndices_nonempty (kind := kind) hact
  obtain ⟨qStar, hqQ, hq_eq⟩ := Finset.exists_mem_eq_inf' hQne fun q ↦ bfsScore kind g x q
  obtain ⟨jStar, hjI0, hj_eq⟩ :=
    Finset.exists_mem_eq_sup' hinact fun j ↦ bfsScore kind g x j
  refine ⟨qStar, jStar, hqQ, fun q hq ↦ ?_, hjI0, fun j hj ↦ ?_⟩
  · rw [← hq_eq]
    exact Finset.inf'_le (fun r ↦ bfsScore kind g x r) hq
  · rw [← hj_eq]
    exact Finset.le_sup' (fun r ↦ bfsScore kind g x r) hj

/-- A sorted tail index set `S^π_{[k, n]} = {π i | i : Fin n, k ≤ i.1}` of a permutation `π`.
In `IsZCWSuperSupport`, `π` sorts `-p(-g(x)) = -bfsScore(x)` nonincreasingly, so `S^π_{[k, n]}`
collects the coordinates with the largest symmetry-aware BFS scores `bfsScore`. -/
@[expose, nolint defsWithUnderscore]
def sortedTailSet (π : Equiv.Perm (Fin n)) (k : ℕ) : Finset (Fin n) :=
  (Finset.univ.filter fun i : Fin n ↦ k ≤ i.1).image π

/-- Definitional unfolding of `sortedTailSet`. -/
theorem sortedTailSet_def (π : Equiv.Perm (Fin n)) (k : ℕ) :
    sortedTailSet π k = (Finset.univ.filter fun i : Fin n ↦ k ≤ i.1).image π := rfl

/-- Membership characterization for `sortedTailSet`. -/
@[simp, grind =]
theorem mem_sortedTailSet_iff {π : Equiv.Perm (Fin n)} {k : ℕ} {r : Fin n} :
    r ∈ sortedTailSet π k ↔ k ≤ (π.symm r).1 := by
  simp only [sortedTailSet_def, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩
    simpa using hi
  · intro h
    exact ⟨π.symm r, h, by simp⟩

/-- Whenever `k < n`, the sorted tail set `sortedTailSet π k` is nonempty. -/
theorem sortedTailSet_nonempty {π : Equiv.Perm (Fin n)} {k : ℕ} (hk : k < n) :
    (sortedTailSet π k).Nonempty :=
  ⟨π ⟨k, hk⟩, mem_sortedTailSet_iff.mpr (by simp)⟩

private lemma sortedTailSet_of_ge {π : Equiv.Perm (Fin n)} {k : ℕ} (hk : n ≤ k) :
    sortedTailSet π k = ∅ := by
  ext r
  simp only [mem_sortedTailSet_iff, Finset.notMem_empty, iff_false, not_le]
  exact lt_of_lt_of_le (π.symm r).isLt hk

/-- A permutation `π` is a ZCW sorting permutation at `x` when it sorts `i ↦ -bfsScore kind g x i`
in nonincreasing order (`π ∈ S̃(-p(-g(x)))`), equivalently `i ↦ bfsScore kind g x (π i)` is
monotone nondecreasing. -/
@[expose, nolint defsWithUnderscore]
def IsZCWSortingPerm (kind : SymmetryKind)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (π : Equiv.Perm (Fin n)) : Prop :=
  IsSortingPerm (WithLp.toLp 2 fun i ↦ -bfsScore kind g x i) π

/-- Definitional unfolding of `IsZCWSortingPerm`. -/
theorem isZCWSortingPerm_def (kind : SymmetryKind)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (π : Equiv.Perm (Fin n)) :
    IsZCWSortingPerm kind g x π =
      IsSortingPerm (WithLp.toLp 2 fun i ↦ -bfsScore kind g x i) π := rfl

/-- Monotonicity characterization of `IsZCWSortingPerm`. -/
@[simp, grind =]
theorem isZCWSortingPerm_iff {kind : SymmetryKind}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {π : Equiv.Perm (Fin n)} :
    IsZCWSortingPerm kind g x π ↔ Monotone fun i : Fin n ↦ bfsScore kind g x (π i) := by
  simp only [isZCWSortingPerm_def, isSortingPerm_iff]
  constructor
  · intro h i j hij
    have := h hij
    change -bfsScore kind g x (π j) ≤ -bfsScore kind g x (π i) at this
    linarith
  · intro h i j hij
    change -bfsScore kind g x (π j) ≤ -bfsScore kind g x (π i)
    linarith [h hij]

/-- A subset `T : Finset (Fin n)` is a **ZCW super support** of `x` at cardinality `s` when it
has the form
$T = (S^\pi_{[k, n]} \cup I_1(x) \cup \{j^\ast\}) \setminus \{q^\ast\}$
with $|T| = s$, for some admissible $(q^\ast, j^\ast)$ satisfying `IsZCWExchangeIndices`,
some ZCW sorting permutation $\pi$, and some cutoff $k < n$. -/
@[expose, nolint defsWithUnderscore]
def IsZCWSuperSupport (kind : SymmetryKind) (s : ℕ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (T : Finset (Fin n)) : Prop :=
  ∃ (qStar jStar : Fin n) (π : Equiv.Perm (Fin n)) (k : ℕ),
    k < n ∧
    IsZCWExchangeIndices kind g x qStar jStar ∧
    IsZCWSortingPerm kind g x π ∧
    T = ((sortedTailSet π k ∪ activeSupport x ∪ {jStar}) \ {qStar}) ∧
    T.card = s

/-- Definitional unfolding of `IsZCWSuperSupport`. -/
theorem isZCWSuperSupport_def (kind : SymmetryKind) (s : ℕ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (T : Finset (Fin n)) :
    IsZCWSuperSupport kind s g x T =
      (∃ (qStar jStar : Fin n) (π : Equiv.Perm (Fin n)) (k : ℕ),
        k < n ∧
        IsZCWExchangeIndices kind g x qStar jStar ∧
        IsZCWSortingPerm kind g x π ∧
        T = ((sortedTailSet π k ∪ activeSupport x ∪ {jStar}) \ {qStar}) ∧
        T.card = s) := rfl

/-- Every ZCW super support of `x` at cardinality `s` has cardinality `s`. -/
theorem IsZCWSuperSupport.card_eq {kind : SymmetryKind} {s : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {T : Finset (Fin n)}
    (hT : IsZCWSuperSupport kind s g x T) : T.card = s := by
  rcases hT with ⟨_, _, _, _, _, _, _, _, hcard⟩
  exact hcard

/-- Every vector supported inside a ZCW super support belongs to `sparseSet n s`. -/
theorem IsZCWSuperSupport.mem_sparseSet_of_subset {kind : SymmetryKind} {s : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x y : EuclideanSpace ℝ (Fin n)} {T : Finset (Fin n)}
    (hT : IsZCWSuperSupport kind s g x T) (hy : activeSupport y ⊆ T) :
    y ∈ sparseSet n s := by
  rw [mem_sparseSet_iff, ← card_activeSupport_eq_l0Norm, ← hT.card_eq]
  exact Finset.card_le_card hy

private lemma exists_zcwSortingPerm_tail_last_subset {kind : SymmetryKind}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {qStar jStar : Fin n}
    (hexch : IsZCWExchangeIndices kind g x qStar jStar)
    {π₀ : Equiv.Perm (Fin n)} (hπ₀ : IsZCWSortingPerm kind g x π₀) :
    ∃ π : Equiv.Perm (Fin n), IsZCWSortingPerm kind g x π ∧
      sortedTailSet π (n - 1) ⊆ activeSupport x ∪ {jStar} := by
  obtain ⟨m, _, hm_eq⟩ := Finset.exists_mem_eq_sup'
    ⟨qStar, Finset.mem_univ qStar⟩ (bfsScore kind g x)
  have hm_max : ∀ i : Fin n, bfsScore kind g x i ≤ bfsScore kind g x m := fun i ↦ by
    rw [← hm_eq]
    exact Finset.le_sup' (bfsScore kind g x) (Finset.mem_univ i)
  let rMax : Fin n := if m ∈ activeSupport x then m else jStar
  have hr_mem : rMax ∈ activeSupport x ∪ {jStar} := by
    by_cases hm : m ∈ activeSupport x
    · simp [rMax, hm]
    · simp [rMax, hm]
  have hr_max : ∀ i : Fin n, bfsScore kind g x i ≤ bfsScore kind g x rMax := fun i ↦ by
    by_cases hm : m ∈ activeSupport x
    · simpa [rMax, hm] using hm_max i
    · have hm_inact : m ∈ inactiveSupport x :=
        mem_inactiveSupport_iff.mpr (not_not.mp fun hne ↦ hm (mem_activeSupport_iff.mpr hne))
      have hm_le_j : bfsScore kind g x m ≤ bfsScore kind g x jStar := hexch.2.2.2 m hm_inact
      simpa [rMax, hm] using (hm_max i).trans hm_le_j
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt qStar.pos Nat.one_pos⟩
  let a : Fin n := π₀.symm rMax
  let π : Equiv.Perm (Fin n) := π₀ * Equiv.swap a lastIdx
  have hπ₀_mono : Monotone fun i : Fin n ↦ bfsScore kind g x (π₀ i) :=
    isZCWSortingPerm_iff.mp hπ₀
  have ha_le : a ≤ lastIdx := Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt a.isLt)
  have h_eq : bfsScore kind g x (π₀ a) = bfsScore kind g x (π₀ lastIdx) := by
    refine le_antisymm (hπ₀_mono ha_le) ?_
    simpa [a] using hr_max (π₀ lastIdx)
  have hscore : ∀ u : Fin n, bfsScore kind g x (π u) = bfsScore kind g x (π₀ u) := fun u ↦ by
    by_cases hua : u = a
    · subst hua
      simp [π, Equiv.Perm.mul_apply, h_eq]
    · by_cases hul : u = lastIdx
      · subst hul
        simp [π, Equiv.Perm.mul_apply, h_eq]
      · simp [π, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hua hul]
  refine ⟨π, isZCWSortingPerm_iff.mpr fun i j hij ↦ ?_, fun r hr ↦ ?_⟩
  · dsimp only
    rw [hscore i, hscore j]
    exact hπ₀_mono hij
  · have hge : n - 1 ≤ (π.symm r).1 := mem_sortedTailSet_iff.mp hr
    have hsym : π.symm r = lastIdx :=
      Fin.ext (le_antisymm (Nat.le_sub_one_of_lt (π.symm r).isLt) hge)
    have hr_eq : r = rMax := by
      have h1 : r = π lastIdx := by simpa using congrArg π hsym
      rw [h1]
      simp [π, Equiv.Perm.mul_apply, a]
    simpa [hr_eq] using hr_mem

/-- Allowing `k ≤ n` instead of `k < n` defines the exact same set of ZCW super supports. -/
theorem isZCWSuperSupport_iff_exists_le {kind : SymmetryKind} {s : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {T : Finset (Fin n)} :
    IsZCWSuperSupport kind s g x T ↔
      ∃ (qStar jStar : Fin n) (π : Equiv.Perm (Fin n)) (k : ℕ),
        k ≤ n ∧
        IsZCWExchangeIndices kind g x qStar jStar ∧
        IsZCWSortingPerm kind g x π ∧
        T = ((sortedTailSet π k ∪ activeSupport x ∪ {jStar}) \ {qStar}) ∧
        T.card = s := by
  constructor
  · rintro ⟨qStar, jStar, π, k, hk_lt, hexch, hπ, hT, hcard⟩
    exact ⟨qStar, jStar, π, k, hk_lt.le, hexch, hπ, hT, hcard⟩
  · rintro ⟨qStar, jStar, π₀, k, hk_le, hexch, hπ₀, hT, hcard⟩
    by_cases hk_lt : k < n
    · exact ⟨qStar, jStar, π₀, k, hk_lt, hexch, hπ₀, hT, hcard⟩
    · have hkn : n ≤ k := Nat.le_of_not_lt hk_lt
      obtain ⟨π, hπ, hsub⟩ := exists_zcwSortingPerm_tail_last_subset hexch hπ₀
      have hTeq :
          T = ((sortedTailSet π (n - 1) ∪ activeSupport x ∪ {jStar}) \ {qStar}) := by
        rw [hT, sortedTailSet_of_ge hkn, Finset.empty_union]
        have hunion : sortedTailSet π (n - 1) ∪ activeSupport x ∪ {jStar} =
            activeSupport x ∪ {jStar} := by
          rw [Finset.union_assoc, Finset.union_eq_right.mpr hsub]
        rw [hunion]
      exact ⟨qStar, jStar, π, n - 1, Nat.sub_lt qStar.pos Nat.one_pos, hexch, hπ, hTeq, hcard⟩

/-- **Existence of ZCW super supports for sparse vectors (`s < n`)**:
for `x ∈ sparseSet n s`, whenever `s < n`, `(activeSupport x).Nonempty`, and
`(inactiveSupport x).Nonempty`, a ZCW super support of cardinality `s` exists (with `k < n`). -/
theorem exists_isZCWSuperSupport {kind : SymmetryKind} {s : ℕ} (hs : s < n)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ sparseSet n s)
    (hact : (activeSupport x).Nonempty) (hinact : (inactiveSupport x).Nonempty) :
    ∃ T : Finset (Fin n), IsZCWSuperSupport kind s g x T := by
  obtain ⟨qStar, jStar, hexch⟩ := exists_isZCWExchangeIndices kind g hact hinact
  obtain ⟨π, hπ⟩ := exists_isSortingPerm (WithLp.toLp 2 fun i ↦ -bfsScore kind g x i)
  let base : Finset (Fin n) := (activeSupport x ∪ {jStar}) \ {qStar}
  have hbase_card : base.card ≤ s := by
    have hq_mem : qStar ∈ activeSupport x := (mem_leastActiveIndices_iff.mp hexch.1).1
    have hj_not : jStar ∉ activeSupport x :=
      Finset.disjoint_right.mp (disjoint_activeSupport_inactiveSupport x) hexch.2.2.1
    have h1 : (activeSupport x ∪ {jStar}).card = (activeSupport x).card + 1 := by
      rw [Finset.card_union_of_disjoint (by simp [hj_not]), Finset.card_singleton]
    have h2 : qStar ∈ activeSupport x ∪ {jStar} := Finset.mem_union_left _ hq_mem
    have h3 : base.card = (activeSupport x).card := by
      rw [show base = (activeSupport x ∪ {jStar}) \ {qStar} from rfl,
        Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr h2), h1, Finset.card_singleton]
      omega
    rw [h3, card_activeSupport_eq_l0Norm]
    exact mem_sparseSet_iff.mp hx
  let Tfun : ℕ → Finset (Fin n) := fun k ↦ (sortedTailSet π k ∪ activeSupport x ∪ {jStar}) \ {qStar}
  have hT_n : (Tfun n).card ≤ s := by
    have hbase_eq : Tfun n = base := by
      dsimp [Tfun, base]
      rw [sortedTailSet_of_ge le_rfl, Finset.empty_union]
    rwa [hbase_eq]
  have hT_0 : s ≤ (Tfun 0).card := by
    have hst_0 : sortedTailSet π 0 = Finset.univ := by
      ext r
      simp
    have h0_eq : Tfun 0 = Finset.univ \ {qStar} := by
      dsimp [Tfun]
      rw [hst_0, Finset.union_eq_left.mpr (Finset.subset_univ _),
        Finset.union_eq_left.mpr (Finset.subset_univ _)]
    have hc : (Finset.univ \ ({qStar} : Finset (Fin n))).card = n - 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr (Finset.mem_univ qStar))]
      simp
    rw [h0_eq, hc]
    omega
  have hstep : ∀ k : ℕ, (Tfun k).card ≤ (Tfun (k + 1)).card + 1 := fun k ↦ by
    by_cases hk_lt : k < n
    · have hsub : Tfun k ⊆ insert (π ⟨k, hk_lt⟩) (Tfun (k + 1)) := by
        intro r hr
        simp only [Tfun, Finset.mem_sdiff, Finset.mem_union, mem_sortedTailSet_iff,
          Finset.mem_singleton] at hr
        by_cases hk1 : k + 1 ≤ (π.symm r).1
        · refine Finset.mem_insert_of_mem ?_
          simp only [Tfun, Finset.mem_sdiff, Finset.mem_union, mem_sortedTailSet_iff,
            Finset.mem_singleton]
          exact ⟨hr.1.elim (fun h ↦ Or.inl (h.elim (fun _ ↦ Or.inl hk1) Or.inr)) Or.inr, hr.2⟩
        · rcases hr.1 with (hk_le | hact_r) | hj
          · have hidx : (π.symm r).1 = k := by omega
            have hr_eq : r = π ⟨k, hk_lt⟩ := by
              have hfin : π.symm r = ⟨k, hk_lt⟩ := Fin.ext hidx
              simpa using congrArg π hfin
            exact Finset.mem_insert.mpr (Or.inl hr_eq)
          · refine Finset.mem_insert_of_mem ?_
            simp only [Tfun, Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
            exact ⟨Or.inl (Or.inr hact_r), hr.2⟩
          · refine Finset.mem_insert_of_mem ?_
            simp only [Tfun, Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
            exact ⟨Or.inr hj, hr.2⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    · have hst_eq : sortedTailSet π k = sortedTailSet π (k + 1) := by
        rw [sortedTailSet_of_ge (by omega), sortedTailSet_of_ge (by omega)]
      have hTeq : Tfun k = Tfun (k + 1) := by simp [Tfun, hst_eq]
      rw [hTeq]
      omega
  have hexists_k : ∃ k ≤ n, (Tfun k).card = s := by
    suffices hmid : ∀ d m : ℕ, m + d = n → s ≤ (Tfun m).card →
        ∃ k, m ≤ k ∧ k ≤ n ∧ (Tfun k).card = s by
      obtain ⟨k, _, hkn, hk_eq⟩ := hmid n 0 (zero_add n) hT_0
      exact ⟨k, hkn, hk_eq⟩
    intro d
    induction d with
    | zero =>
      intro m hmn hge
      have hmeq : m = n := by omega
      subst hmeq
      exact ⟨m, le_rfl, le_rfl, le_antisymm hT_n hge⟩
    | succ d ih =>
      intro m hmd hge
      by_cases heq : (Tfun m).card = s
      · exact ⟨m, le_rfl, by omega, heq⟩
      · have hsucc_ge : s ≤ (Tfun (m + 1)).card := by
          have hs1 := hstep m
          omega
        obtain ⟨k, hmk, hkn, hk_eq⟩ := ih (m + 1) (by omega) hsucc_ge
        exact ⟨k, (Nat.le_succ m).trans hmk, hkn, hk_eq⟩
  obtain ⟨k, hkn, hk_card⟩ := hexists_k
  exact ⟨Tfun k, isZCWSuperSupport_iff_exists_le.mpr
    ⟨qStar, jStar, π, k, hkn, hexch, hπ, rfl, hk_card⟩⟩

/-- **ZCW stationary point**: a point `x* ∈ C ∩ sparseSet n s` is a ZCW
point when it is basic feasible (`IsBasicFeasible C s g x*`) and attains no strictly smaller
objective value on any ZCW super-support subproblem `liftedFixedSupport C T*`. -/
@[expose, nolint defsWithUnderscore]
def IsZCWPoint (kind : SymmetryKind) (C : Set (EuclideanSpace ℝ (Fin n))) (s : ℕ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  IsBasicFeasible C s g x ∧
    ∀ T : Finset (Fin n), IsZCWSuperSupport kind s g x T →
      ∀ y ∈ liftedFixedSupport C T, f x ≤ f y

/-- Definitional unfolding of `IsZCWPoint`. -/
theorem isZCWPoint_def (kind : SymmetryKind) (C : Set (EuclideanSpace ℝ (Fin n))) (s : ℕ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    IsZCWPoint kind C s f g x =
      (IsBasicFeasible C s g x ∧
        ∀ T : Finset (Fin n), IsZCWSuperSupport kind s g x T →
          ∀ y ∈ liftedFixedSupport C T, f x ≤ f y) := rfl

/-- Characterization of `IsZCWPoint` via restricted subproblem minimization. -/
theorem isZCWPoint_iff {kind : SymmetryKind} {C : Set (EuclideanSpace ℝ (Fin n))} {s : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} :
    IsZCWPoint kind C s f g x ↔
      IsBasicFeasible C s g x ∧
        ∀ T : Finset (Fin n), IsZCWSuperSupport kind s g x T →
          ∀ y ∈ liftedFixedSupport C T, f x ≤ f y := Iff.rfl

/-- Every ZCW stationary point is basic feasible. -/
theorem isBasicFeasible_of_isZCWPoint {kind : SymmetryKind}
    {C : Set (EuclideanSpace ℝ (Fin n))} {s : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hx : IsZCWPoint kind C s f g x) :
    IsBasicFeasible C s g x :=
  (isZCWPoint_iff.mp hx).1

/-- **Global minimizers are ZCW stationary (`thm:locmin-ZCW`).** If `C` is convex (with symmetry
class `kind`), `f` has gradient `g xStar` at `xStar`, and `xStar ∈ C ∩ sparseSet n s` is a global
minimizer of `f` over `C ∩ sparseSet n s`, then `xStar` is a ZCW stationary point. -/
theorem isZCWPoint_of_isMinOn {kind : SymmetryKind} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC_conv : Convex ℝ C) {s : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)} (hx_mem : xStar ∈ C ∩ sparseSet n s)
    (hmin : IsMinOn f (C ∩ sparseSet n s) xStar)
    (hgrad : HasFDerivAt f (innerSL ℝ (g xStar)) xStar) :
    IsZCWPoint kind C s f g xStar := by
  have hlifted_min : ∀ L : Finset (Fin n), IsSuperSupport s xStar L →
      ∀ y ∈ liftedFixedSupport C L, f xStar ≤ f y := fun L hL y hy ↦
    hmin (liftedFixedSupport_subset_sparse (isSuperSupport_iff.mp hL).1.le hy)
  refine ⟨isBasicFeasible_of_isMinOn_liftedFixedSupport hC_conv hx_mem hlifted_min hgrad, ?_⟩
  intro T hT y hy
  have hy' := mem_liftedFixedSupport_iff.mp hy
  exact hmin ⟨hy'.1, hT.mem_sparseSet_of_subset hy'.2⟩

/-- **Repaired `lem:activation-to-swap`:** if `x* ∈ C ∩ sparseSet n s` is **basic feasible**
(`IsBasicFeasible`) and violates ZCW stationarity (`¬ IsZCWPoint kind C s f g x*`), then there
exists a ZCW super support `T*` of `x*` and `δ > 0` yielding strict restricted subproblem descent
(`≤ f x* - δ` for any minimizer on `liftedFixedSupport C T*`, and `≤ f x* - 2 * δ` at some
witness in `liftedFixedSupport C T*`). -/
theorem exists_zcwSuperSupport_descent_of_isBasicFeasible {kind : SymmetryKind}
    {C : Set (EuclideanSpace ℝ (Fin n))} {s : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)} (hbf : IsBasicFeasible C s g xStar)
    (hnot : ¬ IsZCWPoint kind C s f g xStar) :
    ∃ (TStar : Finset (Fin n)) (δ : ℝ),
      IsZCWSuperSupport kind s g xStar TStar ∧
      0 < δ ∧
      (∀ zMin ∈ liftedFixedSupport C TStar,
        (∀ z ∈ liftedFixedSupport C TStar, f zMin ≤ f z) → f zMin ≤ f xStar - δ) ∧
      ∃ z ∈ liftedFixedSupport C TStar, f z ≤ f xStar - 2 * δ := by
  rw [isZCWPoint_iff, not_and_or] at hnot
  rcases hnot with hnot_bf | hnot_min
  · exact absurd hbf hnot_bf
  · push Not at hnot_min
    obtain ⟨TStar, hTStar, z₀, hz₀, hfz₀⟩ := hnot_min
    set γ : ℝ := f xStar - f z₀
    have hγ : 0 < γ := sub_pos.mpr hfz₀
    refine ⟨TStar, γ / 2, hTStar, half_pos hγ, fun zMin _ hzMin ↦ ?_, z₀, hz₀, ?_⟩
    · exact (hzMin z₀ hz₀).trans (by dsimp [γ]; linarith)
    · dsimp [γ]; linarith

/-- Infimum formulation of `lem:activation-to-swap`: when `liftedFixedSupport C T*` is nonempty
and `f` is bounded below on it, violation of ZCW stationarity at a basic feasible point `x*`
gives a ZCW super support `T*` and `δ > 0` with `sInf (f '' liftedFixedSupport C T*) ≤ f x* - δ`.
-/
theorem exists_zcwSuperSupport_sInf_le_of_isBasicFeasible {kind : SymmetryKind}
    {C : Set (EuclideanSpace ℝ (Fin n))} {s : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)} (hbf : IsBasicFeasible C s g xStar)
    (hnot : ¬ IsZCWPoint kind C s f g xStar) :
    ∃ (TStar : Finset (Fin n)) (δ : ℝ),
      IsZCWSuperSupport kind s g xStar TStar ∧
      0 < δ ∧
      ((liftedFixedSupport C TStar).Nonempty →
        BddBelow (f '' liftedFixedSupport C TStar) →
        sInf (f '' liftedFixedSupport C TStar) ≤ f xStar - 2 * δ) := by
  obtain ⟨TStar, δ, hTStar, hδ, _, z₀, hz₀, hfz₀⟩ :=
    exists_zcwSuperSupport_descent_of_isBasicFeasible hbf hnot
  exact ⟨TStar, δ, hTStar, hδ, fun _ hbdd ↦ (csInf_le hbdd ⟨z₀, hz₀, rfl⟩).trans hfz₀⟩

/-- **Uniform descent on a fixed support (`lem:uniform-descent`).** If a value (or restricted
subproblem minimum) `φ` satisfies `φ ≤ f x* - 2 * δ` with `δ > 0` and `f` is continuous at `x*`,
then there exists an open neighborhood `N` of `x*` on which `φ ≤ f x - δ`. -/
theorem uniform_descent_on_support {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} (hf : ContinuousAt f xStar) {φ δ : ℝ}
    (hδ : 0 < δ) (hφ : φ ≤ f xStar - 2 * δ) :
    ∃ N ∈ 𝓝 xStar, ∀ x ∈ N, φ ≤ f x - δ := by
  refine ⟨{x | |f x - f xStar| < δ}, ?_, fun x hx ↦ ?_⟩
  · exact (Metric.tendsto_nhds.mp hf.tendsto δ hδ).mono fun x hx ↦ by
      simpa [Real.dist_eq] using hx
  · have htri : f xStar - δ < f x := by linarith [(abs_lt.mp (Set.mem_ofPred_eq.mp hx)).1]
    linarith

end ZCWStationarity

end Papers.arxiv_2606_28124
