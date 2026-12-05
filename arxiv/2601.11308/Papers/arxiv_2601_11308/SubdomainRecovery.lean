module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferhat Sindy, Annalisa Buffa, Marco
   Picasso, "A Recovery-Based Error Indicator for Finite Difference Methods", arXiv:2601.11308,
   https://arxiv.org/abs/2601.11308, DOI: https://doi.org/10.1007/s10915-026-03514-2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_11308.RecoveryIndicator
public import Papers.arxiv_2601_11308.WaveIndicators

import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.MeasureTheory.Function.Lp.Indicator
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Subdomain Broken PPR and Concrete Recovery Bindings for Poisson and Wave Problems

Formalizes:

1. **Piecewise / broken subdomain Cartesian PPR** (§4.1 Numerical example 3 `L530-532`, §4.2
   Numerical example 1 `L593`): over any finite family of pairwise-disjoint open sub-boxes
   `openBox (a_sub s) (b_sub s) ≤ openBox a b` whose union leaves null measure inside `openBox a b`,
   `subdomainCartesianPPR` applies `FiniteElement.cartesianPPR` independently on each subdomain,
   preserving discontinuities across material interfaces. We prove exact subdomain restriction,
   `L^2(openBox a b)` square-additivity `norm_sub_subdomainCartesianPPRToLp_sq_eq_sum`, and
   `O(h^{r+1})` `W^{r+2,∞}` consistency on each smooth subdomain (`poissonEx3BrokenPPR` on the
   `2 × 2` checkerboard quadrants of `poissonEx3Coeff` and `waveHetBrokenPPR` on the two
   heterogeneous halves of `waveHeterogeneousModulus`).
2. **Concrete Poisson and Wave `cartesianPPR` bindings**: connects
   `FiniteElement.cartesianPPRToLpLM` and `FiniteElement.cartesianPPR` directly to
   `poissonLocalIndicator`, `poissonGlobalIndicator`, `waveGlobalIndicator`, and
   `waveRMSGlobalIndicator`, proving boundedness, `W^{r+2,∞}`/`H^{r+2}` consistency,
   superconvergence, two-sided reliability/efficiency sandwiches, and asymptotic exactness.

See `Papers/arxiv_2601_11308/RecoveryWitnesses.lean` for concrete PDE and broken-PPR witnesses.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal BigOperators ContDiff Gradient Topology

namespace Papers.arxiv_2601_11308

/-! ### 1. General Piecewise / Broken Subdomain Cartesian PPR -/

section SubdomainBrokenPPR

/-- Pointwise piecewise / broken subdomain Cartesian PPR operator on `openBox a b`: applies
`FiniteElement.cartesianPPR` separately on each pairwise-disjoint open sub-box
`openBox (a_sub s) (b_sub s)` and vanishes outside their union (`0` on interfaces). -/
def subdomainCartesianPPR {d r : ℕ} {ι : Type*} [Fintype ι]
    (a_sub b_sub : ι → Fin d → ℝ) (M_sub : ι → Fin d → ℕ)
    (hab_sub : ∀ s k, a_sub s k < b_sub s k) (hM2_sub : ∀ s k, 2 ≤ M_sub s k)
    (hr : 1 ≤ r) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ s : ι,
    (FiniteElement.openBox (a_sub s) (b_sub s) : Set (EuclideanSpace ℝ (Fin d))).indicator
      (FiniteElement.cartesianPPR (a_sub s) (b_sub s) (M_sub s) r
        (hab_sub s) (hM2_sub s) hr u) x

@[simp]
theorem subdomainCartesianPPR_apply {d r : ℕ} {ι : Type*} [Fintype ι]
    (a_sub b_sub : ι → Fin d → ℝ) (M_sub : ι → Fin d → ℕ)
    (hab_sub : ∀ s k, a_sub s k < b_sub s k) (hM2_sub : ∀ s k, 2 ≤ M_sub s k)
    (hr : 1 ≤ r) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    subdomainCartesianPPR a_sub b_sub M_sub hab_sub hM2_sub hr u x =
      ∑ s : ι,
        (FiniteElement.openBox (a_sub s) (b_sub s) : Set (EuclideanSpace ℝ (Fin d))).indicator
          (FiniteElement.cartesianPPR (a_sub s) (b_sub s) (M_sub s) r
            (hab_sub s) (hM2_sub s) hr u) x := by rfl

/-- On each open subdomain `openBox (a_sub s₀) (b_sub s₀)`, `subdomainCartesianPPR` coincides
pointwise with the subdomain PPR operator `cartesianPPR (a_sub s₀) (b_sub s₀) (M_sub s₀) r`. -/
theorem subdomainCartesianPPR_eq_on_subdomain {d r : ℕ} {ι : Type*} [Fintype ι]
    (a_sub b_sub : ι → Fin d → ℝ) (M_sub : ι → Fin d → ℕ)
    (hab_sub : ∀ s k, a_sub s k < b_sub s k) (hM2_sub : ∀ s k, 2 ≤ M_sub s k)
    (hdisj : Pairwise (Function.onFun Disjoint fun s : ι ↦
      (FiniteElement.openBox (a_sub s) (b_sub s) : Set (EuclideanSpace ℝ (Fin d)))))
    (hr : 1 ≤ r) (u : EuclideanSpace ℝ (Fin d) → ℝ) {s₀ : ι}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ FiniteElement.openBox (a_sub s₀) (b_sub s₀)) :
    subdomainCartesianPPR a_sub b_sub M_sub hab_sub hM2_sub hr u x =
      FiniteElement.cartesianPPR (a_sub s₀) (b_sub s₀) (M_sub s₀) r
        (hab_sub s₀) (hM2_sub s₀) hr u x := by
  rw [subdomainCartesianPPR_apply]
  refine (Finset.sum_eq_single s₀ (fun s _ hs ↦ ?_)
    (fun hs ↦ absurd (Finset.mem_univ s₀) hs)).trans ?_
  · have hnx : x ∉ (FiniteElement.openBox (a_sub s) (b_sub s) : Set (EuclideanSpace ℝ (Fin d))) :=
      Set.disjoint_left.mp (hdisj hs.symm) hx
    exact Set.indicator_of_notMem hnx _
  · exact Set.indicator_of_mem hx _

/-- Pointwise nodal version of `subdomainCartesianPPR` taking independent nodal arrays `c_sub s`
on each subdomain `openBox (a_sub s) (b_sub s)`. -/
def subdomainCartesianPPRNodal {d r : ℕ} {ι : Type*} [Fintype ι]
    (a_sub b_sub : ι → Fin d → ℝ) (M_sub : ι → Fin d → ℕ)
    (hab_sub : ∀ s k, a_sub s k < b_sub s k) (hM2_sub : ∀ s k, 2 ≤ M_sub s k)
    (hr : 1 ≤ r) (c_sub : ∀ s, FiniteElement.CartesianNodeIdx (M_sub s) r → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ s : ι,
    (FiniteElement.openBox (a_sub s) (b_sub s) : Set (EuclideanSpace ℝ (Fin d))).indicator
      (FiniteElement.cartesianPPRNodal (a_sub s) (b_sub s) (M_sub s) r
        (hab_sub s) (hM2_sub s) hr (c_sub s)) x

theorem subdomainCartesianPPRNodal_eq_on_subdomain {d r : ℕ} {ι : Type*} [Fintype ι]
    (a_sub b_sub : ι → Fin d → ℝ) (M_sub : ι → Fin d → ℕ)
    (hab_sub : ∀ s k, a_sub s k < b_sub s k) (hM2_sub : ∀ s k, 2 ≤ M_sub s k)
    (hdisj : Pairwise (Function.onFun Disjoint fun s : ι ↦
      (FiniteElement.openBox (a_sub s) (b_sub s) : Set (EuclideanSpace ℝ (Fin d)))))
    (hr : 1 ≤ r) (c_sub : ∀ s, FiniteElement.CartesianNodeIdx (M_sub s) r → ℝ) {s₀ : ι}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ FiniteElement.openBox (a_sub s₀) (b_sub s₀)) :
    subdomainCartesianPPRNodal a_sub b_sub M_sub hab_sub hM2_sub hr c_sub x =
      FiniteElement.cartesianPPRNodal (a_sub s₀) (b_sub s₀) (M_sub s₀) r
        (hab_sub s₀) (hM2_sub s₀) hr (c_sub s₀) x := by
  rw [subdomainCartesianPPRNodal]
  refine (Finset.sum_eq_single s₀ (fun s _ hs ↦ ?_)
    (fun hs ↦ absurd (Finset.mem_univ s₀) hs)).trans ?_
  · have hnx : x ∉ (FiniteElement.openBox (a_sub s) (b_sub s) : Set (EuclideanSpace ℝ (Fin d))) :=
      Set.disjoint_left.mp (hdisj hs.symm) hx
    exact Set.indicator_of_notMem hnx _
  · exact Set.indicator_of_mem hx _

private lemma memLp_finset_sum_fun_vec {d : ℕ} {ι : Type*}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {t : Finset ι}
    {f : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ s ∈ t, MemLp (f s) 2 μ) :
    MemLp (fun x ↦ ∑ s ∈ t, f s x) 2 μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hf' : (fun x ↦ ∑ s ∈ insert a t, f s x) = fun x ↦ f a x + ∑ s ∈ t, f s x := by
      ext x; rw [Finset.sum_insert ha]
    rw [hf']
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun s hs ↦ hf s (Finset.mem_insert_of_mem hs))

private lemma memLp_subdomainCartesianPPRNodal {d r : ℕ} {ι : Type*} [Fintype ι]
    {a b : Fin d → ℝ} {a_sub b_sub : ι → Fin d → ℝ} {M_sub : ι → Fin d → ℕ}
    (hab_sub : ∀ s k, a_sub s k < b_sub s k) (hM2_sub : ∀ s k, 2 ≤ M_sub s k)
    (hr : 1 ≤ r) (c_sub : ∀ s, FiniteElement.CartesianNodeIdx (M_sub s) r → ℝ) :
    MemLp (subdomainCartesianPPRNodal a_sub b_sub M_sub hab_sub hM2_sub hr c_sub) 2
      (volume.restrict (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin d)))) := by
  change MemLp (fun x ↦ ∑ s ∈ Finset.univ,
      (FiniteElement.openBox (a_sub s) (b_sub s) : Set (EuclideanSpace ℝ (Fin d))).indicator
        (FiniteElement.cartesianPPRNodal (a_sub s) (b_sub s) (M_sub s) r
          (hab_sub s) (hM2_sub s) hr (c_sub s)) x) 2
    (volume.restrict (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin d))))
  refine memLp_finset_sum_fun_vec fun s _ ↦ ?_
  let f := FiniteElement.cartesianPPRNodal (a_sub s) (b_sub s) (M_sub s) r
    (hab_sub s) (hM2_sub s) hr (c_sub s)
  have hcont : Continuous f := by
    dsimp [f]; simp_rw [FiniteElement.cartesianPPRNodal_def]
    exact FiniteElement.continuous_cartesianPPR (hab_sub s) (hM2_sub s) hr _
  let x₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun k ↦ (a_sub s k + b_sub s k) / 2)
  have hx₀ : x₀ ∈ closure (FiniteElement.openBox (a_sub s) (b_sub s) :
      Set (EuclideanSpace ℝ (Fin d))) := by
    rw [FiniteElement.closure_openBox (hab_sub s)]
    intro k
    change (a_sub s k + b_sub s k) / 2 ∈ Set.Icc (a_sub s k) (b_sub s k)
    exact ⟨by linarith [hab_sub s k], by linarith [hab_sub s k]⟩
  obtain ⟨y₀, _, hy₀⟩ :=
    (FiniteElement.isBounded_openBox (a_sub s) (b_sub s)).isCompact_closure.exists_isMaxOn
      ⟨x₀, hx₀⟩ hcont.norm.continuousOn
  have hmeas : MeasurableSet (FiniteElement.openBox (a_sub s) (b_sub s) :
      Set (EuclideanSpace ℝ (Fin d))) :=
    (FiniteElement.openBox (a_sub s) (b_sub s)).isOpen.measurableSet
  have hvol_ne : (volume.restrict (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin d))))
      (FiniteElement.openBox (a_sub s) (b_sub s) : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤ := by
    rw [Measure.restrict_apply hmeas]
    exact ((measure_mono Set.inter_subset_left).trans_lt
      (FiniteElement.volume_openBox_ne_top _ _).lt_top).ne
  exact TauCeti.memLp_indicator_of_continuousOn_of_norm_le hmeas hvol_ne
    hcont.continuousOn (fun x hx ↦ hy₀ (subset_closure hx))

private lemma tensorLagrangeFun_add {d r : ℕ} {a b : Fin d → ℝ} {M : Fin d → ℕ}
    (c₁ c₂ : FiniteElement.CartesianNodeIdx M r → ℝ) :
    FiniteElement.tensorLagrangeFun a b M r (c₁ + c₂) =
      FiniteElement.tensorLagrangeFun a b M r c₁ +
        FiniteElement.tensorLagrangeFun a b M r c₂ := by
  ext x
  simp only [FiniteElement.tensorLagrangeFun_apply, Pi.add_apply, add_mul,
    Finset.sum_add_distrib]

private lemma tensorLagrangeFun_smul {d r : ℕ} {a b : Fin d → ℝ} {M : Fin d → ℕ}
    (α : ℝ) (c : FiniteElement.CartesianNodeIdx M r → ℝ) :
    FiniteElement.tensorLagrangeFun a b M r (α • c) =
      α • FiniteElement.tensorLagrangeFun a b M r c := by
  ext x
  simp only [FiniteElement.tensorLagrangeFun_apply, Pi.smul_apply, smul_eq_mul, mul_assoc,
    ← Finset.mul_sum]

/-- `L^2(openBox a b)` linear map bundling the piecewise / broken subdomain PPR operator
`subdomainCartesianPPRNodal`. -/
def subdomainCartesianPPRToLp {d r : ℕ} {ι : Type*} [Fintype ι]
    (a b : Fin d → ℝ) (a_sub b_sub : ι → Fin d → ℝ) (M_sub : ι → Fin d → ℕ)
    (hab_sub : ∀ s k, a_sub s k < b_sub s k) (hM2_sub : ∀ s k, 2 ≤ M_sub s k)
    (hr : 1 ≤ r) :
    (∀ s, FiniteElement.CartesianNodeIdx (M_sub s) r → ℝ) →ₗ[ℝ]
      Lp (EuclideanSpace ℝ (Fin d)) 2
        (volume.restrict (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin d)))) where
  toFun c_sub := (memLp_subdomainCartesianPPRNodal hab_sub hM2_sub hr c_sub).toLp
    (subdomainCartesianPPRNodal a_sub b_sub M_sub hab_sub hM2_sub hr c_sub)
  map_add' c₁ c₂ := Lp.ext <| by
    filter_upwards [MemLp.coeFn_toLp (memLp_subdomainCartesianPPRNodal hab_sub hM2_sub hr
        (c₁ + c₂)),
      Lp.coeFn_add ((memLp_subdomainCartesianPPRNodal hab_sub hM2_sub hr c₁).toLp _)
        ((memLp_subdomainCartesianPPRNodal hab_sub hM2_sub hr c₂).toLp _),
      MemLp.coeFn_toLp (memLp_subdomainCartesianPPRNodal hab_sub hM2_sub hr c₁),
      MemLp.coeFn_toLp (memLp_subdomainCartesianPPRNodal hab_sub hM2_sub hr c₂)] with
      x hx hadd h1 h2
    rw [hx, hadd, Pi.add_apply, h1, h2]
    simp only [subdomainCartesianPPRNodal, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hxs : x ∈ (FiniteElement.openBox (a_sub s) (b_sub s) :
        Set (EuclideanSpace ℝ (Fin d)))
    · simp only [Set.indicator_of_mem hxs, FiniteElement.cartesianPPRNodal_def]
      change FiniteElement.cartesianPPR (a_sub s) (b_sub s) (M_sub s) r (hab_sub s) (hM2_sub s) hr
          (FiniteElement.tensorLagrangeFun (a_sub s) (b_sub s) (M_sub s) r (c₁ s + c₂ s)) x =
        FiniteElement.cartesianPPR (a_sub s) (b_sub s) (M_sub s) r (hab_sub s) (hM2_sub s) hr
          (FiniteElement.tensorLagrangeFun (a_sub s) (b_sub s) (M_sub s) r (c₁ s)) x +
        FiniteElement.cartesianPPR (a_sub s) (b_sub s) (M_sub s) r (hab_sub s) (hM2_sub s) hr
          (FiniteElement.tensorLagrangeFun (a_sub s) (b_sub s) (M_sub s) r (c₂ s)) x
      rw [tensorLagrangeFun_add,
        ← FiniteElement.cartesianPPRLM_apply (a_sub s) (b_sub s) (M_sub s) r
          (hab_sub s) (hM2_sub s) hr,
        ← FiniteElement.cartesianPPRLM_apply (a_sub s) (b_sub s) (M_sub s) r
          (hab_sub s) (hM2_sub s) hr,
        ← FiniteElement.cartesianPPRLM_apply (a_sub s) (b_sub s) (M_sub s) r
          (hab_sub s) (hM2_sub s) hr,
        map_add, Pi.add_apply]
    · simp only [Set.indicator_of_notMem hxs, add_zero]
  map_smul' α c := Lp.ext <| by
    filter_upwards [MemLp.coeFn_toLp (memLp_subdomainCartesianPPRNodal hab_sub hM2_sub hr (α • c)),
      Lp.coeFn_smul α ((memLp_subdomainCartesianPPRNodal hab_sub hM2_sub hr c).toLp _),
      MemLp.coeFn_toLp (memLp_subdomainCartesianPPRNodal hab_sub hM2_sub hr c)] with
      x hx hsm h1
    rw [RingHom.id_apply, hx, hsm, Pi.smul_apply, h1]
    simp only [subdomainCartesianPPRNodal, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hxs : x ∈ (FiniteElement.openBox (a_sub s) (b_sub s) :
        Set (EuclideanSpace ℝ (Fin d)))
    · simp only [Set.indicator_of_mem hxs, FiniteElement.cartesianPPRNodal_def]
      change FiniteElement.cartesianPPR (a_sub s) (b_sub s) (M_sub s) r (hab_sub s) (hM2_sub s) hr
          (FiniteElement.tensorLagrangeFun (a_sub s) (b_sub s) (M_sub s) r (α • c s)) x =
        α • FiniteElement.cartesianPPR (a_sub s) (b_sub s) (M_sub s) r (hab_sub s) (hM2_sub s) hr
          (FiniteElement.tensorLagrangeFun (a_sub s) (b_sub s) (M_sub s) r (c s)) x
      rw [tensorLagrangeFun_smul,
        ← FiniteElement.cartesianPPRLM_apply (a_sub s) (b_sub s) (M_sub s) r
          (hab_sub s) (hM2_sub s) hr,
        ← FiniteElement.cartesianPPRLM_apply (a_sub s) (b_sub s) (M_sub s) r
          (hab_sub s) (hM2_sub s) hr,
        map_smul, Pi.smul_apply]
    · simp only [Set.indicator_of_notMem hxs, smul_zero]

theorem coeFn_subdomainCartesianPPRToLp_ae {d r : ℕ} {ι : Type*} [Fintype ι]
    (a b : Fin d → ℝ) (a_sub b_sub : ι → Fin d → ℝ) (M_sub : ι → Fin d → ℕ)
    (hab_sub : ∀ s k, a_sub s k < b_sub s k) (hM2_sub : ∀ s k, 2 ≤ M_sub s k)
    (hr : 1 ≤ r) (c_sub : ∀ s, FiniteElement.CartesianNodeIdx (M_sub s) r → ℝ) :
    (subdomainCartesianPPRToLp a b a_sub b_sub M_sub hab_sub hM2_sub hr c_sub :
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      =ᵐ[volume.restrict (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin d)))]
        subdomainCartesianPPRNodal a_sub b_sub M_sub hab_sub hM2_sub hr c_sub :=
  MemLp.coeFn_toLp (memLp_subdomainCartesianPPRNodal hab_sub hM2_sub hr c_sub)

theorem coeFn_subdomainCartesianPPRToLp_ae_on_subdomain {d r : ℕ} {ι : Type*} [Fintype ι]
    {a b : Fin d → ℝ} {a_sub b_sub : ι → Fin d → ℝ} {M_sub : ι → Fin d → ℕ}
    (hab_sub : ∀ s k, a_sub s k < b_sub s k) (hM2_sub : ∀ s k, 2 ≤ M_sub s k)
    (hsub : ∀ s, FiniteElement.openBox (a_sub s) (b_sub s) ≤ FiniteElement.openBox a b)
    (hdisj : Pairwise (Function.onFun Disjoint fun s : ι ↦
      (FiniteElement.openBox (a_sub s) (b_sub s) : Set (EuclideanSpace ℝ (Fin d)))))
    (hr : 1 ≤ r) (c_sub : ∀ s, FiniteElement.CartesianNodeIdx (M_sub s) r → ℝ) (s : ι) :
    (subdomainCartesianPPRToLp a b a_sub b_sub M_sub hab_sub hM2_sub hr c_sub :
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      =ᵐ[volume.restrict
        (FiniteElement.openBox (a_sub s) (b_sub s) : Set (EuclideanSpace ℝ (Fin d)))]
        (FiniteElement.cartesianPPRToLpLM (a_sub s) (b_sub s) (M_sub s) r
          (hab_sub s) (hM2_sub s) hr (c_sub s) :
          EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) := by
  let Ω_s := (FiniteElement.openBox (a_sub s) (b_sub s) : Set (EuclideanSpace ℝ (Fin d)))
  have hae1 : (subdomainCartesianPPRToLp a b a_sub b_sub M_sub hab_sub hM2_sub hr c_sub :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      =ᵐ[volume.restrict Ω_s]
        subdomainCartesianPPRNodal a_sub b_sub M_sub hab_sub hM2_sub hr c_sub :=
    ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr (hsub s))
      (coeFn_subdomainCartesianPPRToLp_ae a b a_sub b_sub M_sub hab_sub hM2_sub hr c_sub)
  have hae2 : subdomainCartesianPPRNodal a_sub b_sub M_sub hab_sub hM2_sub hr c_sub
      =ᵐ[volume.restrict Ω_s]
        FiniteElement.cartesianPPRNodal (a_sub s) (b_sub s) (M_sub s) r
          (hab_sub s) (hM2_sub s) hr (c_sub s) := by
    rw [Filter.EventuallyEq,
      ae_restrict_iff' (FiniteElement.openBox (a_sub s) (b_sub s)).isOpen.measurableSet]
    exact Filter.Eventually.of_forall fun x hx ↦
      subdomainCartesianPPRNodal_eq_on_subdomain a_sub b_sub M_sub hab_sub hM2_sub hdisj hr c_sub hx
  simp only [FiniteElement.cartesianPPRNodal_def] at hae2
  exact (hae1.trans hae2).trans
    (FiniteElement.coeFn_cartesianPPRToLpLM_ae (hab_sub s) (hM2_sub s) hr (c_sub s)).symm

/-- Exact subdomain `L^2` squared error additivity:
`‖g - subdomainCartesianPPRToLp ... c_sub‖_{L^2(Ω)}^2` equals the sum over `s` of
`‖g_s - cartesianPPRToLpLM ... (c_sub s)‖_{L^2(Ω_s)}^2`. -/
theorem norm_sub_subdomainCartesianPPRToLp_sq_eq_sum {d r : ℕ} {ι : Type*} [Fintype ι]
    {a b : Fin d → ℝ} {a_sub b_sub : ι → Fin d → ℝ} {M_sub : ι → Fin d → ℕ}
    (hab_sub : ∀ s k, a_sub s k < b_sub s k) (hM2_sub : ∀ s k, 2 ≤ M_sub s k)
    (hsub : ∀ s, FiniteElement.openBox (a_sub s) (b_sub s) ≤ FiniteElement.openBox a b)
    (hdisj : Pairwise (Function.onFun Disjoint fun s : ι ↦
      (FiniteElement.openBox (a_sub s) (b_sub s) : Set (EuclideanSpace ℝ (Fin d)))))
    (hnull : volume ((FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin d))) \
      ⋃ s : ι, (FiniteElement.openBox (a_sub s) (b_sub s) :
        Set (EuclideanSpace ℝ (Fin d)))) = 0)
    (hr : 1 ≤ r) (c_sub : ∀ s, FiniteElement.CartesianNodeIdx (M_sub s) r → ℝ)
    (g : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin d)))))
    (g_sub : ∀ s, Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (FiniteElement.openBox (a_sub s) (b_sub s) :
        Set (EuclideanSpace ℝ (Fin d)))))
    (hg_ae : ∀ s, (g_sub s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      =ᵐ[volume.restrict (FiniteElement.openBox (a_sub s) (b_sub s) :
        Set (EuclideanSpace ℝ (Fin d)))] g) :
    ‖g - subdomainCartesianPPRToLp a b a_sub b_sub M_sub hab_sub hM2_sub hr c_sub‖ ^ 2 =
      ∑ s : ι,
        ‖g_sub s - FiniteElement.cartesianPPRToLpLM (a_sub s) (b_sub s) (M_sub s) r
          (hab_sub s) (hM2_sub s) hr (c_sub s)‖ ^ 2 := by
  let G := subdomainCartesianPPRToLp a b a_sub b_sub M_sub hab_sub hM2_sub hr c_sub
  let G_s : ∀ s, Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (FiniteElement.openBox (a_sub s) (b_sub s) :
        Set (EuclideanSpace ℝ (Fin d)))) := fun s ↦
    FiniteElement.cartesianPPRToLpLM (a_sub s) (b_sub s) (M_sub s) r
      (hab_sub s) (hM2_sub s) hr (c_sub s)
  have hae_set :
      (⋃ s : ι, (FiniteElement.openBox (a_sub s) (b_sub s) :
        Set (EuclideanSpace ℝ (Fin d)))) =ᵐ[volume]
        (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [ae_eq_set]
    exact ⟨by rw [Set.sdiff_eq_empty.mpr (Set.iUnion_subset fun s ↦
      SetLike.coe_subset_coe.mpr (hsub s)), measure_empty], hnull⟩
  have hint : IntegrableOn (fun x ↦ ‖(g - G) x‖ ^ 2)
      (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin d))) volume :=
    (Lp.memLp (g - G)).integrable_norm_pow two_ne_zero
  rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq (g - G), ← setIntegral_congr_set hae_set,
    integral_iUnion_fintype
      (fun s ↦ (FiniteElement.openBox (a_sub s) (b_sub s)).isOpen.measurableSet) hdisj
      (fun s ↦ hint.mono_set (SetLike.coe_subset_coe.mpr (hsub s)))]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq (g_sub s - G_s s)]
  have h1 := coeFn_subdomainCartesianPPRToLp_ae_on_subdomain hab_sub hM2_sub hsub hdisj hr c_sub s
  have h2 := Lp.coeFn_sub (g_sub s) (G_s s)
  have h3 := ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr (hsub s))
    (Lp.coeFn_sub g G)
  refine integral_congr_ae ?_
  filter_upwards [h1, h2, h3, hg_ae s] with x hxG hsub1 hsub2 hgx
  rw [hsub1, hsub2, Pi.sub_apply, Pi.sub_apply, hxG, hgx]

end SubdomainBrokenPPR

/-! ### 2. Poisson Example 3 and Wave Example 1 Subdomain Broken PPR -/

section BenchmarkSubdomains

private lemma volume_coord_eq_const_2d (k : Fin 2) (c : ℝ) :
    volume {x : EuclideanSpace ℝ (Fin 2) | x k = c} = 0 := by
  let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i ↦ if i = k then c else 0)
  let ek : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i ↦ if i = k then (1 : ℝ) else 0)
  let p : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ := ⟨⟨fun x ↦ x k, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  have hp_ne : LinearMap.ker p ≠ ⊤ := fun htop ↦ by
    have hev : p ek = 1 := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    rw [LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top)] at hev
    exact one_ne_zero hev.symm
  have hsub : {x : EuclideanSpace ℝ (Fin 2) | x k = c} =
      (fun x ↦ x + (-v₀)) ⁻¹' (LinearMap.ker p : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext x; change x k = c ↔ (x + (-v₀)) k = 0
    simp only [PiLp.add_apply, PiLp.neg_apply, v₀, ↓reduceIte]; exact sub_eq_zero.symm
  rw [hsub, MeasureTheory.measure_preimage_add_right]
  exact MeasureTheory.Measure.addHaar_submodule volume (LinearMap.ker p) hp_ne

private lemma volume_coord_eq_const_3d (k : Fin 3) (c : ℝ) :
    volume {x : EuclideanSpace ℝ (Fin 3) | x k = c} = 0 := by
  let v₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun i ↦ if i = k then c else 0)
  let ek : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun i ↦ if i = k then (1 : ℝ) else 0)
  let p : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ := ⟨⟨fun x ↦ x k, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  have hp_ne : LinearMap.ker p ≠ ⊤ := fun htop ↦ by
    have hev : p ek = 1 := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    rw [LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top)] at hev
    exact one_ne_zero hev.symm
  have hsub : {x : EuclideanSpace ℝ (Fin 3) | x k = c} =
      (fun x ↦ x + (-v₀)) ⁻¹' (LinearMap.ker p : Set (EuclideanSpace ℝ (Fin 3))) := by
    ext x; change x k = c ↔ (x + (-v₀)) k = 0
    simp only [PiLp.add_apply, PiLp.neg_apply, v₀, ↓reduceIte]; exact sub_eq_zero.symm
  rw [hsub, MeasureTheory.measure_preimage_add_right]
  exact MeasureTheory.Measure.addHaar_submodule volume (LinearMap.ker p) hp_ne

/-- Lower endpoint of the `s`-th quadrant box `(s ∈ Fin 2 × Fin 2)` of `(0, 1)^2` for Poisson
Numerical Example 3. -/
def poissonEx3Lower (s : Fin 2 × Fin 2) : Fin 2 → ℝ :=
  ![if s.1.1 = 0 then 0 else 1 / 2, if s.2.1 = 0 then 0 else 1 / 2]

@[simp]
theorem poissonEx3Lower_apply (s : Fin 2 × Fin 2) :
    poissonEx3Lower s =
      ![if s.1.1 = 0 then 0 else 1 / 2, if s.2.1 = 0 then 0 else 1 / 2] := by rfl

/-- Upper endpoint of the `s`-th quadrant box `(s ∈ Fin 2 × Fin 2)` of `(0, 1)^2` for Poisson
Numerical Example 3. -/
def poissonEx3Upper (s : Fin 2 × Fin 2) : Fin 2 → ℝ :=
  ![if s.1.1 = 0 then 1 / 2 else 1, if s.2.1 = 0 then 1 / 2 else 1]

@[simp]
theorem poissonEx3Upper_apply (s : Fin 2 × Fin 2) :
    poissonEx3Upper s =
      ![if s.1.1 = 0 then 1 / 2 else 1, if s.2.1 = 0 then 1 / 2 else 1] := by rfl

/-- The four open constant-coefficient quadrant subdomains `Ω_s` of `(0, 1)^2` for
`poissonEx3Coeff` (`§4.1 Numerical example 3`). -/
abbrev poissonEx3Subdomain (s : Fin 2 × Fin 2) : Opens (EuclideanSpace ℝ (Fin 2)) :=
  FiniteElement.openBox (poissonEx3Lower s) (poissonEx3Upper s)

theorem poissonEx3Subdomain_side_lt (s : Fin 2 × Fin 2) (k : Fin 2) :
    poissonEx3Lower s k < poissonEx3Upper s k := by
  fin_cases s <;> fin_cases k <;> norm_num [poissonEx3Lower, poissonEx3Upper]

theorem poissonEx3Subdomain_le (s : Fin 2 × Fin 2) :
    poissonEx3Subdomain s ≤ unitSquare := fun x hx ↦ by
  rw [FiniteElement.mem_openBox_iff] at hx
  rw [mem_unitSquare_iff, Fin.forall_fin_two]
  have hk0 := hx 0; have hk1 := hx 1
  rcases s with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    (dsimp [poissonEx3Lower, poissonEx3Upper] at hk0 hk1;
     exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)

theorem pairwise_disjoint_poissonEx3Subdomain :
    Pairwise (Function.onFun Disjoint fun s : Fin 2 × Fin 2 ↦
      (poissonEx3Subdomain s : Set (EuclideanSpace ℝ (Fin 2)))) := by
  intro s t hst
  rw [Function.onFun, Set.disjoint_left]
  intro x hxs hxt
  change x ∈ poissonEx3Subdomain s at hxs
  change x ∈ poissonEx3Subdomain t at hxt
  rw [FiniteElement.mem_openBox_iff] at hxs hxt
  rcases s with ⟨i₁, j₁⟩; rcases t with ⟨i₂, j₂⟩
  fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂
  all_goals first
    | exact absurd rfl hst
    | (have hs0 := hxs 0; have ht0 := hxt 0; dsimp [poissonEx3Lower, poissonEx3Upper] at hs0 ht0;
       linarith)
    | (have hs1 := hxs 1; have ht1 := hxt 1; dsimp [poissonEx3Lower, poissonEx3Upper] at hs1 ht1;
       linarith)

theorem volume_unitSquare_sdiff_iUnion_poissonEx3Subdomain :
    volume ((unitSquare : Set (EuclideanSpace ℝ (Fin 2))) \
      ⋃ s : Fin 2 × Fin 2, (poissonEx3Subdomain s : Set (EuclideanSpace ℝ (Fin 2)))) = 0 := by
  have hsub : (unitSquare : Set (EuclideanSpace ℝ (Fin 2))) \
      ⋃ s : Fin 2 × Fin 2, (poissonEx3Subdomain s : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      {x : EuclideanSpace ℝ (Fin 2) | x 0 = 1 / 2} ∪
      {x : EuclideanSpace ℝ (Fin 2) | x 1 = 1 / 2} := by
    intro x ⟨hx_sq, hx_not⟩
    change x ∈ unitSquare at hx_sq; rw [mem_unitSquare_iff] at hx_sq
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    have hx0 : x 0 < 1 / 2 ∨ 1 / 2 < x 0 := lt_or_gt_of_ne hnot.1
    have hx1 : x 1 < 1 / 2 ∨ 1 / 2 < x 1 := lt_or_gt_of_ne hnot.2
    rcases hx0 with h0 | h0 <;> rcases hx1 with h1 | h1
    · refine hx_not (Set.mem_iUnion.mpr ⟨(0, 0), ?_⟩)
      change x ∈ poissonEx3Subdomain (0, 0)
      rw [FiniteElement.mem_openBox_iff]; intro k
      fin_cases k
      · exact ⟨(hx_sq 0).1, by simpa [poissonEx3Upper] using h0⟩
      · exact ⟨(hx_sq 1).1, by simpa [poissonEx3Upper] using h1⟩
    · refine hx_not (Set.mem_iUnion.mpr ⟨(0, 1), ?_⟩)
      change x ∈ poissonEx3Subdomain (0, 1)
      rw [FiniteElement.mem_openBox_iff]; intro k
      fin_cases k
      · exact ⟨(hx_sq 0).1, by simpa [poissonEx3Upper] using h0⟩
      · exact ⟨by simpa [poissonEx3Lower] using h1, (hx_sq 1).2⟩
    · refine hx_not (Set.mem_iUnion.mpr ⟨(1, 0), ?_⟩)
      change x ∈ poissonEx3Subdomain (1, 0)
      rw [FiniteElement.mem_openBox_iff]; intro k
      fin_cases k
      · exact ⟨by simpa [poissonEx3Lower] using h0, (hx_sq 0).2⟩
      · exact ⟨(hx_sq 1).1, by simpa [poissonEx3Upper] using h1⟩
    · refine hx_not (Set.mem_iUnion.mpr ⟨(1, 1), ?_⟩)
      change x ∈ poissonEx3Subdomain (1, 1)
      rw [FiniteElement.mem_openBox_iff]; intro k
      fin_cases k
      · exact ⟨by simpa [poissonEx3Lower] using h0, (hx_sq 0).2⟩
      · exact ⟨by simpa [poissonEx3Lower] using h1, (hx_sq 1).2⟩
  refine measure_mono_null hsub ?_
  rw [measure_union_null_iff]
  exact ⟨volume_coord_eq_const_2d 0 (1 / 2), volume_coord_eq_const_2d 1 (1 / 2)⟩

/-- On each open quadrant `poissonEx3Subdomain s`, the discontinuous coefficient `poissonEx3Coeff`
is identically constant (`1/2` on `s = (0,0), (1,1)` and `10` on `s = (0,1), (1,0)`). -/
theorem poissonEx3Coeff_eq_on_subdomain (s : Fin 2 × Fin 2)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ poissonEx3Subdomain s) :
    poissonEx3Coeff x = if s.1 = s.2 then 1 / 2 else 10 := by
  rw [FiniteElement.mem_openBox_iff] at hx
  have hx0 := hx 0; have hx1 := hx 1
  rw [poissonEx3Coeff_apply]
  rcases s with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> dsimp [poissonEx3Lower, poissonEx3Upper] at hx0 hx1
  · rw [ite_eq_left (Or.inl ⟨hx0.2.le, hx1.2.le⟩), ite_eq_left rfl]
  · rw [ite_eq_right (fun h ↦ by rcases h with ⟨_, h1⟩ | ⟨h0, _⟩ <;> linarith),
      ite_eq_right (by decide)]
  · rw [ite_eq_right (fun h ↦ by rcases h with ⟨h0, _⟩ | ⟨_, h1⟩ <;> linarith),
      ite_eq_right (by decide)]
  · rw [ite_eq_left (Or.inr ⟨hx0.1, hx1.1⟩), ite_eq_left rfl]

/-- Broken subdomain PPR operator for Poisson Numerical Example 3 on `(0, 1)^2`, applying
`cartesianPPR` separately on each constant-`a` quadrant `poissonEx3Subdomain s`. -/
def poissonEx3BrokenPPR (r : ℕ) (M_sub : (Fin 2 × Fin 2) → Fin 2 → ℕ)
    (hM2_sub : ∀ s k, 2 ≤ M_sub s k) (hr : 1 ≤ r) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  subdomainCartesianPPR poissonEx3Lower poissonEx3Upper M_sub
    poissonEx3Subdomain_side_lt hM2_sub hr u x

/-- Piecewise broken `L^2((0, 1)^2)` PPR operator for Poisson Numerical Example 3. -/
def poissonEx3BrokenPPRToLp (r : ℕ) (M_sub : (Fin 2 × Fin 2) → Fin 2 → ℕ)
    (hM2_sub : ∀ s k, 2 ≤ M_sub s k) (hr : 1 ≤ r) :
    (∀ s, FiniteElement.CartesianNodeIdx (M_sub s) r → ℝ) →ₗ[ℝ]
      Lp (EuclideanSpace ℝ (Fin 2)) 2
        (volume.restrict (unitSquare : Set (EuclideanSpace ℝ (Fin 2)))) :=
  subdomainCartesianPPRToLp (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) poissonEx3Lower poissonEx3Upper M_sub
    poissonEx3Subdomain_side_lt hM2_sub hr

/-- `W^{r+2, ∞}` consistency on each quadrant of `poissonEx3BrokenPPRToLp`: when `u` restricts to
a `W^{r+2, ∞}` function with continuous representative `f_sub s` on each quadrant `s`, the broken
global `L^2((0, 1)^2)` recovery error satisfies optimal `O(h^{r+1})` convergence. -/
theorem poissonEx3BrokenPPR_consistency {r : ℕ} (hr : 1 ≤ r) {γ : ℝ} (hγ1 : 1 ≤ γ)
    (u_grad : Lp (EuclideanSpace ℝ (Fin 2)) 2
      (volume.restrict (unitSquare : Set (EuclideanSpace ℝ (Fin 2)))))
    (u_sub : ∀ s : Fin 2 × Fin 2, TauCeti.Wkp volume (poissonEx3Subdomain s) ⊤ (r + 2))
    (f_sub : (Fin 2 × Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hf_sub : ∀ s, ContinuousOn (f_sub s)
      (closure (poissonEx3Subdomain s : Set (EuclideanSpace ℝ (Fin 2)))))
    (hu_ae : ∀ s, (TauCeti.Wkp.value (r + 2) (u_sub s) : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (poissonEx3Subdomain s : Set (EuclideanSpace ℝ (Fin 2)))] f_sub s)
    (hg_ae : ∀ s,
      (let _instQ : IsFiniteMeasure
          (volume.restrict (poissonEx3Subdomain s : Set (EuclideanSpace ℝ (Fin 2)))) :=
        ⟨by rw [Measure.restrict_apply_univ]
            exact (FiniteElement.volume_openBox_ne_top _ _).lt_top⟩
       (TauCeti.W1p.gradient
          (TauCeti.W1p.ofExponentLE (p := 2) (q := ⊤) le_top
            (TauCeti.Wkp.firstOrder (r + 1) (u_sub s))) :
          EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        =ᵐ[volume.restrict (poissonEx3Subdomain s : Set (EuclideanSpace ℝ (Fin 2)))] u_grad)) :
    ∃ C > 0, ∀ (M_sub : (Fin 2 × Fin 2) → Fin 2 → ℕ) (hM2_sub : ∀ s k, 2 ≤ M_sub s k),
      (∀ s, FiniteElement.HasBoundedAspectRatio (fun _ ↦ 0)
        (fun k ↦ (poissonEx3Upper s k - poissonEx3Lower s k) / (M_sub s k : ℝ)) γ) →
      ‖u_grad - poissonEx3BrokenPPRToLp r M_sub hM2_sub hr
          (fun s ν ↦ f_sub s (FiniteElement.cartesianNode (poissonEx3Lower s)
            (poissonEx3Upper s) (M_sub s) r ν))‖ ≤
        C * (∑ s : Fin 2 × Fin 2,
          (FiniteElement.cartesianMeshSize (poissonEx3Lower s) (poissonEx3Upper s)
            (M_sub s)) ^ (2 * (r + 1))) ^ ((1 : ℝ) / 2) := by
  obtain ⟨C₀, hC₀, hcons⟩ := FiniteElement.exists_cartesianPPR_wkpTop_consistency_const
    (d := 2) (r := r) (by decide) hr hγ1
  let B : Fin 2 × Fin 2 → ℝ := fun s ↦
    C₀ * ((∏ k, (poissonEx3Upper s k - poissonEx3Lower s k)) ^ ((1 : ℝ) / 2)) *
      ‖TauCeti.Wkp.iteratedGradient (r + 1) (u_sub s)‖
  let C : ℝ := √(∑ s : Fin 2 × Fin 2, B s ^ 2) + 1
  have hC_pos : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC_pos, fun M_sub hM2_sub hγ_sub ↦ ?_⟩
  let g_sub : ∀ s : Fin 2 × Fin 2, Lp (EuclideanSpace ℝ (Fin 2)) 2
      (volume.restrict (poissonEx3Subdomain s : Set (EuclideanSpace ℝ (Fin 2)))) := fun s ↦
    let _instQ : IsFiniteMeasure
        (volume.restrict (poissonEx3Subdomain s : Set (EuclideanSpace ℝ (Fin 2)))) :=
      ⟨by rw [Measure.restrict_apply_univ]
          exact (FiniteElement.volume_openBox_ne_top _ _).lt_top⟩
    TauCeti.W1p.gradient
      (TauCeti.W1p.ofExponentLE (p := 2) (q := ⊤) le_top
        (TauCeti.Wkp.firstOrder (r + 1) (u_sub s)))
  let c_sub : ∀ s, FiniteElement.CartesianNodeIdx (M_sub s) r → ℝ :=
    fun s ν ↦ f_sub s (FiniteElement.cartesianNode (poissonEx3Lower s)
      (poissonEx3Upper s) (M_sub s) r ν)
  have hsq := norm_sub_subdomainCartesianPPRToLp_sq_eq_sum
    (a := 0) (b := 1) (a_sub := poissonEx3Lower) (b_sub := poissonEx3Upper)
    poissonEx3Subdomain_side_lt hM2_sub poissonEx3Subdomain_le
    pairwise_disjoint_poissonEx3Subdomain
    volume_unitSquare_sdiff_iUnion_poissonEx3Subdomain hr c_sub u_grad g_sub hg_ae
  have hterm : ∀ s : Fin 2 × Fin 2,
      ‖g_sub s - FiniteElement.cartesianPPRToLpLM (poissonEx3Lower s) (poissonEx3Upper s)
          (M_sub s) r (poissonEx3Subdomain_side_lt s) (hM2_sub s) hr (c_sub s)‖ ^ 2 ≤
        B s ^ 2 * ((FiniteElement.cartesianMeshSize (poissonEx3Lower s) (poissonEx3Upper s)
          (M_sub s)) ^ (r + 1)) ^ 2 := fun s ↦ by
    have h1 := hcons (poissonEx3Subdomain_side_lt s) (hM2_sub s) (hγ_sub s)
      (u_sub s) (f_sub s) (hf_sub s) (hu_ae s)
    have h1' : ‖g_sub s - FiniteElement.cartesianPPRToLpLM (poissonEx3Lower s)
          (poissonEx3Upper s) (M_sub s) r (poissonEx3Subdomain_side_lt s) (hM2_sub s) hr
          (c_sub s)‖ ≤
        B s * (FiniteElement.cartesianMeshSize (poissonEx3Lower s) (poissonEx3Upper s)
          (M_sub s)) ^ (r + 1) := by
      refine h1.trans_eq ?_; dsimp [B]; ring
    have hnn : 0 ≤ B s * (FiniteElement.cartesianMeshSize (poissonEx3Lower s)
        (poissonEx3Upper s) (M_sub s)) ^ (r + 1) := by
      refine mul_nonneg ?_ (pow_nonneg (FiniteElement.cartesianMeshSize_pos (by decide)
        (poissonEx3Subdomain_side_lt s) (fun k ↦ by have := hM2_sub s k; omega)).le _)
      dsimp [B]
      exact mul_nonneg (mul_nonneg hC₀.le (Real.rpow_nonneg (Finset.prod_nonneg fun k _ ↦
        (sub_pos.mpr (poissonEx3Subdomain_side_lt s k)).le) _)) (norm_nonneg _)
    calc ‖g_sub s - _‖ ^ 2
        ≤ (B s * (FiniteElement.cartesianMeshSize (poissonEx3Lower s)
            (poissonEx3Upper s) (M_sub s)) ^ (r + 1)) ^ 2 := by
          nlinarith [norm_nonneg (g_sub s - FiniteElement.cartesianPPRToLpLM (poissonEx3Lower s)
            (poissonEx3Upper s) (M_sub s) r (poissonEx3Subdomain_side_lt s)
            (hM2_sub s) hr (c_sub s))]
      _ = B s ^ 2 * ((FiniteElement.cartesianMeshSize (poissonEx3Lower s)
            (poissonEx3Upper s) (M_sub s)) ^ (r + 1)) ^ 2 := by ring
  have hsum_bd :
      ∑ s : Fin 2 × Fin 2,
        ‖g_sub s - FiniteElement.cartesianPPRToLpLM (poissonEx3Lower s) (poissonEx3Upper s)
          (M_sub s) r (poissonEx3Subdomain_side_lt s) (hM2_sub s) hr (c_sub s)‖ ^ 2 ≤
      C ^ 2 * ∑ s : Fin 2 × Fin 2,
        (FiniteElement.cartesianMeshSize (poissonEx3Lower s) (poissonEx3Upper s)
          (M_sub s)) ^ (2 * (r + 1)) := by
    have hle1 : ∑ s : Fin 2 × Fin 2, B s ^ 2 *
          ((FiniteElement.cartesianMeshSize (poissonEx3Lower s) (poissonEx3Upper s)
            (M_sub s)) ^ (r + 1)) ^ 2 ≤
        (∑ s : Fin 2 × Fin 2, B s ^ 2) *
          ∑ s : Fin 2 × Fin 2, ((FiniteElement.cartesianMeshSize (poissonEx3Lower s)
            (poissonEx3Upper s) (M_sub s)) ^ (r + 1)) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ ↦ ?_
      exact mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun t _ ↦ sq_nonneg (B t)) (Finset.mem_univ s)) (sq_nonneg _)
    have hC_sq : ∑ s : Fin 2 × Fin 2, B s ^ 2 ≤ C ^ 2 := by
      have hsq_eq : (√(∑ s : Fin 2 × Fin 2, B s ^ 2)) ^ 2 = ∑ s : Fin 2 × Fin 2, B s ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      dsimp [C]; nlinarith [Real.sqrt_nonneg (∑ s : Fin 2 × Fin 2, B s ^ 2)]
    calc ∑ s, ‖g_sub s - _‖ ^ 2
        ≤ ∑ s, B s ^ 2 * ((FiniteElement.cartesianMeshSize (poissonEx3Lower s)
            (poissonEx3Upper s) (M_sub s)) ^ (r + 1)) ^ 2 :=
          Finset.sum_le_sum fun s _ ↦ hterm s
      _ ≤ (∑ s, B s ^ 2) * ∑ s, ((FiniteElement.cartesianMeshSize (poissonEx3Lower s)
            (poissonEx3Upper s) (M_sub s)) ^ (r + 1)) ^ 2 := hle1
      _ ≤ C ^ 2 * ∑ s, ((FiniteElement.cartesianMeshSize (poissonEx3Lower s)
            (poissonEx3Upper s) (M_sub s)) ^ (r + 1)) ^ 2 :=
          mul_le_mul_of_nonneg_right hC_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ = C ^ 2 * ∑ s, (FiniteElement.cartesianMeshSize (poissonEx3Lower s)
            (poissonEx3Upper s) (M_sub s)) ^ (2 * (r + 1)) := by
          congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [← pow_mul, mul_comm]
  rw [show poissonEx3BrokenPPRToLp r M_sub hM2_sub hr c_sub =
      subdomainCartesianPPRToLp 0 1 poissonEx3Lower poissonEx3Upper M_sub
        poissonEx3Subdomain_side_lt hM2_sub hr c_sub from rfl,
    ← Real.sqrt_sq (norm_nonneg _), hsq]
  refine (Real.sqrt_le_sqrt hsum_bd).trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC_pos.le, Real.sqrt_eq_rpow]

/-- Lower endpoint of the `s`-th half-cylinder (`s : Fin 2`, `x₁ < 1/2` vs `x₁ > 1/2`) of
`(0, 1)^2 × (0, T)` for Wave Numerical Example 1. -/
def waveHetLower (s : Fin 2) : Fin 3 → ℝ :=
  ![if s.1 = 0 then 0 else 1 / 2, 0, 0]

/-- Upper endpoint of the `s`-th half-cylinder (`s : Fin 2`) of `(0, 1)^2 × (0, T)`. -/
def waveHetUpper (T : ℝ) (s : Fin 2) : Fin 3 → ℝ :=
  ![if s.1 = 0 then 1 / 2 else 1, 1, T]

/-- Left and right constant-modulus open space-time subdomains `Ω₀ = (0, 1/2) × (0, 1) × (0, T)`
and `Ω₁ = (1/2, 1) × (0, 1) × (0, T)` for `waveHeterogeneousModulus` (`§4.2 Numerical example 1`).
-/
abbrev waveHetSubdomain (T : ℝ) (s : Fin 2) : Opens (EuclideanSpace ℝ (Fin 3)) :=
  FiniteElement.openBox (waveHetLower s) (waveHetUpper T s)

theorem waveHetSubdomain_side_lt {T : ℝ} (hT : 0 < T) (s : Fin 2) (k : Fin 3) :
    waveHetLower s k < waveHetUpper T s k := by
  fin_cases s <;> fin_cases k <;> norm_num [waveHetLower, waveHetUpper, hT]

theorem waveHetSubdomain_le (T : ℝ) (s : Fin 2) :
    waveHetSubdomain T s ≤ waveSpaceTimeDomain T := fun z hz ↦ by
  rw [FiniteElement.mem_openBox_iff] at hz
  rw [mem_waveSpaceTimeDomain_iff]
  have h0 := hz 0; have h1 := hz 1; have h2 := hz 2
  fin_cases s <;>
    (dsimp [waveHetLower, waveHetUpper] at h0 h1 h2;
     exact ⟨⟨by linarith, by linarith⟩, h1, h2⟩)

theorem pairwise_disjoint_waveHetSubdomain (T : ℝ) :
    Pairwise (Function.onFun Disjoint fun s : Fin 2 ↦
      (waveHetSubdomain T s : Set (EuclideanSpace ℝ (Fin 3)))) := by
  intro s t hst
  rw [Function.onFun, Set.disjoint_left]
  intro z hzs hzt
  change z ∈ waveHetSubdomain T s at hzs
  change z ∈ waveHetSubdomain T t at hzt
  rw [FiniteElement.mem_openBox_iff] at hzs hzt
  have hs0 := hzs 0; have ht0 := hzt 0
  fin_cases s <;> fin_cases t <;>
    first
    | exact absurd rfl hst
    | (dsimp [waveHetLower, waveHetUpper] at hs0 ht0; linarith)

theorem volume_waveSpaceTimeDomain_sdiff_iUnion_waveHetSubdomain (T : ℝ) :
    volume ((waveSpaceTimeDomain T : Set (EuclideanSpace ℝ (Fin 3))) \
      ⋃ s : Fin 2, (waveHetSubdomain T s : Set (EuclideanSpace ℝ (Fin 3)))) = 0 := by
  have hsub : (waveSpaceTimeDomain T : Set (EuclideanSpace ℝ (Fin 3))) \
      ⋃ s : Fin 2, (waveHetSubdomain T s : Set (EuclideanSpace ℝ (Fin 3))) ⊆
      {z : EuclideanSpace ℝ (Fin 3) | z 0 = 1 / 2} := by
    intro z ⟨hz_dom, hz_not⟩
    change z ∈ waveSpaceTimeDomain T at hz_dom; rw [mem_waveSpaceTimeDomain_iff] at hz_dom
    by_contra hne
    rcases lt_or_gt_of_ne hne with h0 | h0
    · refine hz_not (Set.mem_iUnion.mpr ⟨0, ?_⟩)
      change z ∈ waveHetSubdomain T 0
      rw [FiniteElement.mem_openBox_iff]; intro k
      fin_cases k
      · exact ⟨hz_dom.1.1, by simpa [waveHetUpper] using h0⟩
      · exact hz_dom.2.1
      · exact hz_dom.2.2
    · refine hz_not (Set.mem_iUnion.mpr ⟨1, ?_⟩)
      change z ∈ waveHetSubdomain T 1
      rw [FiniteElement.mem_openBox_iff]; intro k
      fin_cases k
      · exact ⟨by simpa [waveHetLower] using h0, hz_dom.1.2⟩
      · exact hz_dom.2.1
      · exact hz_dom.2.2
  exact measure_mono_null hsub (volume_coord_eq_const_3d 0 (1 / 2))

/-- On each half-cylinder `waveHetSubdomain T s`, the bulk modulus `waveHeterogeneousModulus` is
identically constant (`1` on `s = 0`, `1/2` on `s = 1`). -/
theorem waveHeterogeneousModulus_eq_on_subdomain (T : ℝ) (s : Fin 2)
    {z : EuclideanSpace ℝ (Fin 3)} (hz : z ∈ waveHetSubdomain T s) :
    waveHeterogeneousModulus (waveSpatialProj z) = if s.1 = 0 then 1 else 1 / 2 := by
  rw [FiniteElement.mem_openBox_iff] at hz
  have hz0 := hz 0
  rw [waveHeterogeneousModulus_apply, waveSpatialProj_zero]
  fin_cases s
  · dsimp [waveHetLower, waveHetUpper] at hz0
    simp only [↓reduceIte]; rw [ite_eq_left hz0.2.le]
  · dsimp [waveHetLower, waveHetUpper] at hz0
    rw [ite_eq_right (not_le.mpr hz0.1), ite_eq_right (by decide)]

/-- Broken subdomain PPR operator for Wave Numerical Example 1 on `(0, 1)^2 × (0, T)`. -/
def waveHetBrokenPPR (T : ℝ) (hT : 0 < T) (r : ℕ) (M_sub : Fin 2 → Fin 3 → ℕ)
    (hM2_sub : ∀ s k, 2 ≤ M_sub s k) (hr : 1 ≤ r) (u : EuclideanSpace ℝ (Fin 3) → ℝ)
    (z : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  subdomainCartesianPPR waveHetLower (waveHetUpper T) M_sub
    (waveHetSubdomain_side_lt hT) hM2_sub hr u z

/-- Piecewise broken `L^2((0, 1)^2 × (0, T))` PPR operator for Wave Numerical Example 1. -/
def waveHetBrokenPPRToLp (T : ℝ) (hT : 0 < T) (r : ℕ) (M_sub : Fin 2 → Fin 3 → ℕ)
    (hM2_sub : ∀ s k, 2 ≤ M_sub s k) (hr : 1 ≤ r) :
    (∀ s, FiniteElement.CartesianNodeIdx (M_sub s) r → ℝ) →ₗ[ℝ]
      WaveGradLp T :=
  subdomainCartesianPPRToLp (0 : Fin 3 → ℝ) ![1, 1, T] waveHetLower (waveHetUpper T) M_sub
    (waveHetSubdomain_side_lt hT) hM2_sub hr

/-- `W^{r+2, ∞}` consistency on each half-cylinder of `waveHetBrokenPPRToLp`: yields global
`O(h^{r+1})` recovery consistency in `L^2((0, 1)^2 × (0, T))` across the material interface
`x₁ = 1/2`. -/
theorem waveHetBrokenPPR_consistency {T : ℝ} (hT : 0 < T) {r : ℕ} (hr : 1 ≤ r)
    {γ : ℝ} (hγ1 : 1 ≤ γ) (u_grad : WaveGradLp T)
    (u_sub : ∀ s : Fin 2, TauCeti.Wkp volume (waveHetSubdomain T s) ⊤ (r + 2))
    (f_sub : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ)
    (hf_sub : ∀ s, ContinuousOn (f_sub s)
      (closure (waveHetSubdomain T s : Set (EuclideanSpace ℝ (Fin 3)))))
    (hu_ae : ∀ s, (TauCeti.Wkp.value (r + 2) (u_sub s) : EuclideanSpace ℝ (Fin 3) → ℝ)
      =ᵐ[volume.restrict (waveHetSubdomain T s : Set (EuclideanSpace ℝ (Fin 3)))] f_sub s)
    (hg_ae : ∀ s,
      (let _instQ : IsFiniteMeasure
          (volume.restrict (waveHetSubdomain T s : Set (EuclideanSpace ℝ (Fin 3)))) :=
        ⟨by rw [Measure.restrict_apply_univ]
            exact (FiniteElement.volume_openBox_ne_top _ _).lt_top⟩
       (TauCeti.W1p.gradient
          (TauCeti.W1p.ofExponentLE (p := 2) (q := ⊤) le_top
            (TauCeti.Wkp.firstOrder (r + 1) (u_sub s))) :
          EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
        =ᵐ[volume.restrict (waveHetSubdomain T s : Set (EuclideanSpace ℝ (Fin 3)))] u_grad)) :
    ∃ C > 0, ∀ (M_sub : Fin 2 → Fin 3 → ℕ) (hM2_sub : ∀ s k, 2 ≤ M_sub s k),
      (∀ s, FiniteElement.HasBoundedAspectRatio (fun _ ↦ 0)
        (fun k ↦ (waveHetUpper T s k - waveHetLower s k) / (M_sub s k : ℝ)) γ) →
      ‖u_grad - waveHetBrokenPPRToLp T hT r M_sub hM2_sub hr
          (fun s ν ↦ f_sub s (FiniteElement.cartesianNode (waveHetLower s)
            (waveHetUpper T s) (M_sub s) r ν))‖ ≤
        C * (∑ s : Fin 2,
          (FiniteElement.cartesianMeshSize (waveHetLower s) (waveHetUpper T s)
            (M_sub s)) ^ (2 * (r + 1))) ^ ((1 : ℝ) / 2) := by
  obtain ⟨C₀, hC₀, hcons⟩ := FiniteElement.exists_cartesianPPR_wkpTop_consistency_const
    (d := 3) (r := r) (by decide) hr hγ1
  let B : Fin 2 → ℝ := fun s ↦
    C₀ * ((∏ k, (waveHetUpper T s k - waveHetLower s k)) ^ ((1 : ℝ) / 2)) *
      ‖TauCeti.Wkp.iteratedGradient (r + 1) (u_sub s)‖
  let C : ℝ := √(∑ s : Fin 2, B s ^ 2) + 1
  have hC_pos : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC_pos, fun M_sub hM2_sub hγ_sub ↦ ?_⟩
  let g_sub : ∀ s : Fin 2, Lp (EuclideanSpace ℝ (Fin 3)) 2
      (volume.restrict (waveHetSubdomain T s : Set (EuclideanSpace ℝ (Fin 3)))) := fun s ↦
    let _instQ : IsFiniteMeasure
        (volume.restrict (waveHetSubdomain T s : Set (EuclideanSpace ℝ (Fin 3)))) :=
      ⟨by rw [Measure.restrict_apply_univ]
          exact (FiniteElement.volume_openBox_ne_top _ _).lt_top⟩
    TauCeti.W1p.gradient
      (TauCeti.W1p.ofExponentLE (p := 2) (q := ⊤) le_top
        (TauCeti.Wkp.firstOrder (r + 1) (u_sub s)))
  let c_sub : ∀ s, FiniteElement.CartesianNodeIdx (M_sub s) r → ℝ :=
    fun s ν ↦ f_sub s (FiniteElement.cartesianNode (waveHetLower s)
      (waveHetUpper T s) (M_sub s) r ν)
  have hsq := norm_sub_subdomainCartesianPPRToLp_sq_eq_sum
    (a := 0) (b := ![1, 1, T]) (a_sub := waveHetLower) (b_sub := waveHetUpper T)
    (waveHetSubdomain_side_lt hT) hM2_sub (waveHetSubdomain_le T)
    (pairwise_disjoint_waveHetSubdomain T)
    (volume_waveSpaceTimeDomain_sdiff_iUnion_waveHetSubdomain T) hr c_sub u_grad g_sub hg_ae
  have hterm : ∀ s : Fin 2,
      ‖g_sub s - FiniteElement.cartesianPPRToLpLM (waveHetLower s) (waveHetUpper T s)
          (M_sub s) r (waveHetSubdomain_side_lt hT s) (hM2_sub s) hr (c_sub s)‖ ^ 2 ≤
        B s ^ 2 * ((FiniteElement.cartesianMeshSize (waveHetLower s) (waveHetUpper T s)
          (M_sub s)) ^ (r + 1)) ^ 2 := fun s ↦ by
    have h1 := hcons (waveHetSubdomain_side_lt hT s) (hM2_sub s) (hγ_sub s)
      (u_sub s) (f_sub s) (hf_sub s) (hu_ae s)
    have h1' : ‖g_sub s - FiniteElement.cartesianPPRToLpLM (waveHetLower s)
          (waveHetUpper T s) (M_sub s) r (waveHetSubdomain_side_lt hT s) (hM2_sub s) hr
          (c_sub s)‖ ≤
        B s * (FiniteElement.cartesianMeshSize (waveHetLower s) (waveHetUpper T s)
          (M_sub s)) ^ (r + 1) := by
      refine h1.trans_eq ?_; dsimp [B]; ring
    have hnn : 0 ≤ B s * (FiniteElement.cartesianMeshSize (waveHetLower s)
        (waveHetUpper T s) (M_sub s)) ^ (r + 1) := by
      refine mul_nonneg ?_ (pow_nonneg (FiniteElement.cartesianMeshSize_pos (by decide)
        (waveHetSubdomain_side_lt hT s) (fun k ↦ by have := hM2_sub s k; omega)).le _)
      dsimp [B]
      exact mul_nonneg (mul_nonneg hC₀.le (Real.rpow_nonneg (Finset.prod_nonneg fun k _ ↦
        (sub_pos.mpr (waveHetSubdomain_side_lt hT s k)).le) _)) (norm_nonneg _)
    calc ‖g_sub s - _‖ ^ 2
        ≤ (B s * (FiniteElement.cartesianMeshSize (waveHetLower s)
            (waveHetUpper T s) (M_sub s)) ^ (r + 1)) ^ 2 := by
          nlinarith [norm_nonneg (g_sub s - FiniteElement.cartesianPPRToLpLM (waveHetLower s)
            (waveHetUpper T s) (M_sub s) r (waveHetSubdomain_side_lt hT s)
            (hM2_sub s) hr (c_sub s))]
      _ = B s ^ 2 * ((FiniteElement.cartesianMeshSize (waveHetLower s)
            (waveHetUpper T s) (M_sub s)) ^ (r + 1)) ^ 2 := by ring
  have hsum_bd :
      ∑ s : Fin 2,
        ‖g_sub s - FiniteElement.cartesianPPRToLpLM (waveHetLower s) (waveHetUpper T s)
          (M_sub s) r (waveHetSubdomain_side_lt hT s) (hM2_sub s) hr (c_sub s)‖ ^ 2 ≤
      C ^ 2 * ∑ s : Fin 2,
        (FiniteElement.cartesianMeshSize (waveHetLower s) (waveHetUpper T s)
          (M_sub s)) ^ (2 * (r + 1)) := by
    have hle1 : ∑ s : Fin 2, B s ^ 2 *
          ((FiniteElement.cartesianMeshSize (waveHetLower s) (waveHetUpper T s)
            (M_sub s)) ^ (r + 1)) ^ 2 ≤
        (∑ s : Fin 2, B s ^ 2) *
          ∑ s : Fin 2, ((FiniteElement.cartesianMeshSize (waveHetLower s)
            (waveHetUpper T s) (M_sub s)) ^ (r + 1)) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ ↦ ?_
      exact mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun t _ ↦ sq_nonneg (B t)) (Finset.mem_univ s)) (sq_nonneg _)
    have hC_sq : ∑ s : Fin 2, B s ^ 2 ≤ C ^ 2 := by
      have hsq_eq : (√(∑ s : Fin 2, B s ^ 2)) ^ 2 = ∑ s : Fin 2, B s ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      dsimp [C]; nlinarith [Real.sqrt_nonneg (∑ s : Fin 2, B s ^ 2)]
    calc ∑ s, ‖g_sub s - _‖ ^ 2
        ≤ ∑ s, B s ^ 2 * ((FiniteElement.cartesianMeshSize (waveHetLower s)
            (waveHetUpper T s) (M_sub s)) ^ (r + 1)) ^ 2 :=
          Finset.sum_le_sum fun s _ ↦ hterm s
      _ ≤ (∑ s, B s ^ 2) * ∑ s, ((FiniteElement.cartesianMeshSize (waveHetLower s)
            (waveHetUpper T s) (M_sub s)) ^ (r + 1)) ^ 2 := hle1
      _ ≤ C ^ 2 * ∑ s, ((FiniteElement.cartesianMeshSize (waveHetLower s)
            (waveHetUpper T s) (M_sub s)) ^ (r + 1)) ^ 2 :=
          mul_le_mul_of_nonneg_right hC_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ = C ^ 2 * ∑ s, (FiniteElement.cartesianMeshSize (waveHetLower s)
            (waveHetUpper T s) (M_sub s)) ^ (2 * (r + 1)) := by
          congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [← pow_mul, mul_comm]
  rw [show waveHetBrokenPPRToLp T hT r M_sub hM2_sub hr c_sub =
      subdomainCartesianPPRToLp 0 ![1, 1, T] waveHetLower (waveHetUpper T) M_sub
        (waveHetSubdomain_side_lt hT) hM2_sub hr c_sub from rfl,
    ← Real.sqrt_sq (norm_nonneg _), hsq]
  refine (Real.sqrt_le_sqrt hsum_bd).trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC_pos.le, Real.sqrt_eq_rpow]

end BenchmarkSubdomains

/-! ### 3. Concrete Poisson and Wave PPR Bindings -/

section ConcreteBindings

/-- Concrete Cartesian PPR gradient recovery field `G_h u_h ∈ L^2((0, 1)^2; ℝ^2)` constructed
directly from FD nodal values `u_fd : ℕ → ℕ → ℝ` on the `K × K` mesh (`2 ≤ K`, `1 ≤ r`). -/
def poissonPPR (K r : ℕ) (hK : 2 ≤ K) (hr : 1 ≤ r) (u_fd : ℕ → ℕ → ℝ) :
    Lp (EuclideanSpace ℝ (Fin 2)) 2
      (volume.restrict (unitSquare : Set (EuclideanSpace ℝ (Fin 2)))) :=
  FiniteElement.cartesianPPRToLpLM (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) (fun _ ↦ K) r
    unitSquare_side_lt (fun _ ↦ hK) hr (fun ν ↦ u_fd (ν 0).1 (ν 1).1)

theorem poissonPPR_def (K r : ℕ) (hK : 2 ≤ K) (hr : 1 ≤ r) (u_fd : ℕ → ℕ → ℝ) :
    poissonPPR K r hK hr u_fd =
      FiniteElement.cartesianPPRToLpLM (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) (fun _ ↦ K) r
        unitSquare_side_lt (fun _ ↦ hK) hr (fun ν ↦ u_fd (ν 0).1 (ν 1).1) := by rfl

/-- `H^{r+2}` consistency of `poissonPPR` (`d = 2 < 2(r + 2)` holds for all `r ≥ 1`):
`‖∇u - G_h(I_h^r u)‖_{L^2((0,1)^2)} ≤ C h^{r+1} |u|_{H^{r+2}((0,1)^2)}`. -/
theorem poisson_cartesianPPR_h_consistency {r : ℕ} (hr : 1 ≤ r)
    (u : TauCeti.Wkp volume unitSquare 2 (r + 2)) (u_fn : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hu_cont : ContinuousOn u_fn (closure (unitSquare : Set (EuclideanSpace ℝ (Fin 2)))))
    (hu_ae : (TauCeti.Wkp.value (r + 2) u : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (unitSquare : Set (EuclideanSpace ℝ (Fin 2)))] u_fn) :
    ∃ C > 0, ∀ {N K : ℕ} (hK : 2 ≤ K), N + 1 = r * K →
      FiniteElement.recoveredGradientErrorNorm unitSquare
        (FiniteElement.lowerOrderN unitSquare (by omega : 1 ≤ r + 2) u)
        (poissonPPR K r hK hr (fun i j ↦ u_fn (poissonGridPoint N i j))) ≤
        C * (poissonMeshSize N r) ^ (r + 1) *
          FiniteElement.sobolevSeminorm unitSquare (r + 2) (r + 2) le_rfl u := by
  obtain ⟨C, hC, hcons⟩ := paperPPR_consistency_h_sobolev (d := 2) (by decide) hr (by omega)
    (γ := 1) le_rfl
  refine ⟨C, hC, fun {N K} hK hdiv ↦ ?_⟩
  rw [← cartesianMeshSize_eq_poissonMeshSize (by omega : 1 ≤ K) hr hdiv]
  have hppr : poissonPPR K r hK hr (fun i j ↦ u_fn (poissonGridPoint N i j)) =
      FiniteElement.cartesianPPRToLpLM (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) (fun _ ↦ K) r
        unitSquare_side_lt (fun _ ↦ hK) hr
        (fun ν ↦ u_fn (FiniteElement.cartesianNode 0 1 (fun _ ↦ K) r ν)) := by
    dsimp [poissonPPR]; congr 1; ext ν; rw [cartesianNode_eq_poissonGridPoint hdiv ν]
  rw [hppr]
  exact hcons unitSquare_side_lt (fun _ ↦ hK) (hasBoundedAspectRatio_poissonMesh (by omega))
    u u_fn hu_cont hu_ae

/-- Cell-level and global `H^1` boundedness of `poissonPPR` (`eq:bdd`). -/
theorem poisson_cartesianPPR_bounded {r : ℕ} (hr : 1 ≤ r) :
    ∃ C > 0, ∀ (K : ℕ) (hK : 2 ≤ K) (u_fd : ℕ → ℕ → ℝ),
      ‖poissonPPR K r hK hr u_fd‖ ≤
        C * FiniteElement.sobolevSeminorm unitSquare 1 1 le_rfl
          (poissonFDInterp K r (by omega) hr u_fd) := by
  obtain ⟨C, hC, hbdd⟩ := FiniteElement.exists_cartesianPPR_bounded_const (d := 2) (by decide) hr
    (γ := 1) le_rfl
  refine ⟨C, hC, fun K hK u_fd ↦ ?_⟩
  rw [poissonPPR, poissonFDInterp_def]
  exact hbdd 0 1 (fun _ ↦ K) unitSquare_side_lt (fun _ ↦ hK)
    (hasBoundedAspectRatio_poissonMesh (by omega)) (fun ν ↦ u_fd (ν 0).1 (ν 1).1)

/-- End-to-end asymptotic exactness of `poissonGlobalIndicator (poissonPPR K r hK hr u_fd) u_h`
for the 2D Poisson problem (`u ∈ H^{r+2}(Ω)`): derives consistency, boundedness, and
superconvergence internally and concludes `|η_h / |u - u_h|_{H^1} - 1| ≤ C₃ h^ρ`. -/
theorem poisson_cartesianPPR_superconvergence_and_exactness {r : ℕ} (hr : 1 ≤ r)
    {ρ C_sc C₁ : ℝ} (hρ1 : ρ ≤ 1) (hC₁ : 0 < C₁)
    (u : TauCeti.Wkp volume unitSquare 2 (r + 2)) (u_fn : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hu_cont : ContinuousOn u_fn (closure (unitSquare : Set (EuclideanSpace ℝ (Fin 2)))))
    (hu_ae : (TauCeti.Wkp.value (r + 2) u : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (unitSquare : Set (EuclideanSpace ℝ (Fin 2)))] u_fn) :
    let u₁ := FiniteElement.lowerOrderN unitSquare (by omega : 1 ≤ r + 2) u
    ∃ C_sup > 0, ∃ C₃ > 0, ∀ {N K : ℕ} (hK : 2 ≤ K), N + 1 = r * K →
      ∀ (u_fd : ℕ → ℕ → ℝ),
        let u_h := poissonFDInterp K r (by omega) hr u_fd
        let g_h := poissonPPR K r hK hr u_fd
        FiniteElement.sobolevSeminorm unitSquare 1 1 le_rfl
          (poissonExactInterp K r (by omega) hr u_fn - u_h) ≤
          C_sc * (poissonMeshSize N r) ^ ((r : ℝ) + ρ) →
        C₁ * (poissonMeshSize N r) ^ r ≤ FiniteElement.gradientErrorNorm unitSquare u₁ u_h →
        FiniteElement.recoveredGradientErrorNorm unitSquare u₁ g_h ≤
          C_sup * (poissonMeshSize N r) ^ ((r : ℝ) + ρ) ∧
        poissonGlobalIndicator g_h u_h =
          √(∑ i : Fin K, ∑ j : Fin K, poissonLocalIndicator K i j g_h u_h ^ 2) ∧
        |FiniteElement.effectivityIndex (poissonGlobalIndicator g_h u_h)
            (FiniteElement.gradientErrorNorm unitSquare u₁ u_h) - 1| ≤
          C₃ * (poissonMeshSize N r) ^ ρ := by
  intro u₁
  obtain ⟨C_sup, hC_sup, hsup⟩ := paperPPR_superconvergence_of_supercloseness_h_sobolev (d := 2)
    (by decide) hr (by omega) (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) unitSquare_side_lt
    (γ := 1) (C_sc := C_sc) le_rfl hρ1 u u_fn hu_cont hu_ae
  refine ⟨C_sup, hC_sup, C_sup / C₁, div_pos hC_sup hC₁, fun {N K} hK hdiv u_fd hsc hlow ↦ ?_⟩
  let u_h := poissonFDInterp K r (by omega) hr u_fd
  let g_h := poissonPPR K r hK hr u_fd
  have hsc' : FiniteElement.sobolevSeminorm (FiniteElement.openBox 0 1) 1 1 le_rfl
      (FiniteElement.tensorLagrangeToWkp 0 1 (fun _ ↦ K) r unitSquare_side_lt
          (fun _ ↦ by omega) hr
          (fun ν ↦ u_fn (FiniteElement.cartesianNode 0 1 (fun _ ↦ K) r ν)) -
        FiniteElement.tensorLagrangeToWkp 0 1 (fun _ ↦ K) r unitSquare_side_lt
          (fun _ ↦ by omega) hr (fun ν ↦ u_fd (ν 0).1 (ν 1).1)) ≤
      C_sc * (FiniteElement.cartesianMeshSize (0 : Fin 2 → ℝ) 1 (fun _ ↦ K)) ^
        ((r : ℝ) + ρ) := by
    rw [cartesianMeshSize_eq_poissonMeshSize (by omega : 1 ≤ K) hr hdiv]
    rw [← poissonExactInterp_def, ← poissonFDInterp_def]
    exact hsc
  have hsup_bd := hsup (fun _ ↦ hK) (hasBoundedAspectRatio_poissonMesh (by omega))
    (fun ν ↦ u_fd (ν 0).1 (ν 1).1) hsc'
  rw [cartesianMeshSize_eq_poissonMeshSize (by omega : 1 ≤ K) hr hdiv] at hsup_bd
  have hsup_bd' : FiniteElement.recoveredGradientErrorNorm unitSquare u₁ g_h ≤
      C_sup * (poissonMeshSize N r) ^ ((r : ℝ) + ρ) := hsup_bd
  refine ⟨hsup_bd', poissonGlobalIndicator_eq_sqrt_sum (by omega : 1 ≤ K) g_h u_h, ?_⟩
  exact poisson_indicator_asymptotic_exactness hr hC₁ hlow hsup_bd'

/-- Concrete Cartesian PPR gradient recovery field `G_h u_h ∈ L^2((0, 1)^2 × (0, T); ℝ^3)` for
the 2D space-time wave equation (`2 ≤ K_x, 2 ≤ K_t, 1 ≤ r`). -/
def wavePPR {T : ℝ} (hT : 0 < T) (K_x K_t r : ℕ) (hKx : 2 ≤ K_x) (hKt : 2 ≤ K_t)
    (hr : 1 ≤ r) (u_fd : ℕ → ℕ → ℕ → ℝ) : WaveGradLp T :=
  FiniteElement.cartesianPPRToLpLM (0 : Fin 3 → ℝ) ![1, 1, T] ![K_x, K_x, K_t] r
    (waveSpaceTimeDomain_side_lt hT) (fun k ↦ by fin_cases k <;> assumption) hr
    (fun ν ↦ u_fd (ν 0).1 (ν 1).1 (ν 2).1)

theorem wavePPR_def {T : ℝ} (hT : 0 < T) (K_x K_t r : ℕ) (hKx : 2 ≤ K_x) (hKt : 2 ≤ K_t)
    (hr : 1 ≤ r) (u_fd : ℕ → ℕ → ℕ → ℝ) :
    wavePPR hT K_x K_t r hKx hKt hr u_fd =
      FiniteElement.cartesianPPRToLpLM (0 : Fin 3 → ℝ) ![1, 1, T] ![K_x, K_x, K_t] r
        (waveSpaceTimeDomain_side_lt hT) (fun k ↦ by fin_cases k <;> assumption) hr
        (fun ν ↦ u_fd (ν 0).1 (ν 1).1 (ν 2).1) := by rfl

/-- Pointwise continuous representative `G_h u_h : ℝ^3 → ℝ^3` of `wavePPR`, suitable for
time-slice evaluation in `waveRMSGlobalIndicator` on the final slab `(T - r Δt, T)`. -/
def wavePPRFun {T : ℝ} (hT : 0 < T) (K_x K_t r : ℕ) (hKx : 2 ≤ K_x) (hKt : 2 ≤ K_t)
    (hr : 1 ≤ r) (u_fd : ℕ → ℕ → ℕ → ℝ) : WaveGradField :=
  FiniteElement.cartesianPPRNodal (0 : Fin 3 → ℝ) ![1, 1, T] ![K_x, K_x, K_t] r
    (waveSpaceTimeDomain_side_lt hT) (fun k ↦ by fin_cases k <;> assumption) hr
    (fun ν ↦ u_fd (ν 0).1 (ν 1).1 (ν 2).1)

theorem wavePPRFun_def {T : ℝ} (hT : 0 < T) (K_x K_t r : ℕ) (hKx : 2 ≤ K_x) (hKt : 2 ≤ K_t)
    (hr : 1 ≤ r) (u_fd : ℕ → ℕ → ℕ → ℝ) :
    wavePPRFun hT K_x K_t r hKx hKt hr u_fd =
      FiniteElement.cartesianPPRNodal (0 : Fin 3 → ℝ) ![1, 1, T] ![K_x, K_x, K_t] r
        (waveSpaceTimeDomain_side_lt hT) (fun k ↦ by fin_cases k <;> assumption) hr
        (fun ν ↦ u_fd (ν 0).1 (ν 1).1 (ν 2).1) := by rfl

/-- Pointwise gradient `∇_{x,t} u_h` on each cuboid interior (constructed via `fderiv` of the
continuous piecewise `Q_r` Lagrange function `waveFDInterpFun`), matching `iteratedGradient 0 u_h`
a.e. inside every space-time cell and bounded on `[0, 1]^2 × [0, T]`. -/
def waveFDInterpGradFun (T : ℝ) (K_x K_t r : ℕ) (u_fd : ℕ → ℕ → ℕ → ℝ) : WaveGradField :=
  fun z ↦ ∇ (waveFDInterpFun T K_x K_t r u_fd) z

theorem waveFDInterpGradFun_def (T : ℝ) (K_x K_t r : ℕ) (u_fd : ℕ → ℕ → ℕ → ℝ) :
    waveFDInterpGradFun T K_x K_t r u_fd =
      fun z ↦ ∇ (waveFDInterpFun T K_x K_t r u_fd) z := by rfl

/-- `H^1` boundedness of `wavePPR` on shape-regular space-time cuboid meshes (`eq:bdd`). -/
theorem wave_cartesianPPR_bounded {r : ℕ} (hr : 1 ≤ r) {γ : ℝ} (hγ : 1 ≤ γ) :
    ∃ C > 0, ∀ {T : ℝ} (hT : 0 < T) {N_x N_t K_x K_t : ℕ}
      (hKx : 2 ≤ K_x) (hKt : 2 ≤ K_t), N_x + 1 = r * K_x → N_t + 1 = r * K_t →
      waveMeshSize N_x N_t r T ≤
        γ * min ((r : ℝ) / ((N_x : ℝ) + 1)) ((r : ℝ) * T / ((N_t : ℝ) + 1)) →
      ∀ (u_fd : ℕ → ℕ → ℕ → ℝ),
        ‖wavePPR hT K_x K_t r hKx hKt hr u_fd‖ ≤
          C * waveNonNaturalNorm (waveFDInterp hT K_x K_t r (by omega) (by omega) hr u_fd) := by
  obtain ⟨C, hC, hbdd⟩ := FiniteElement.exists_cartesianPPR_bounded_const (d := 3) (by decide) hr
    hγ
  refine ⟨C, hC, fun {T} hT {N_x N_t K_x K_t} hKx hKt hdiv_x hdiv_t hcfl u_fd ↦ ?_⟩
  have hbar := (hasBoundedAspectRatio_waveMesh_iff hT (by omega : 1 ≤ K_x) (by omega : 1 ≤ K_t)
    hr hdiv_x hdiv_t).mpr ⟨lt_of_lt_of_le zero_lt_one hγ, hcfl⟩
  rw [waveNonNaturalNorm_eq_sobolevSeminorm, wavePPR, waveFDInterp_def]
  exact hbdd 0 ![1, 1, T] ![K_x, K_x, K_t] (waveSpaceTimeDomain_side_lt hT)
    (fun k ↦ by fin_cases k <;> assumption) hbar (fun ν ↦ u_fd (ν 0).1 (ν 1).1 (ν 2).1)

/-- `W^{r+2, ∞}` consistency of `wavePPR` on shape-regular space-time cuboid meshes (`d = 3`). -/
theorem wave_cartesianPPR_wkpTop_consistency {r : ℕ} (hr : 1 ≤ r) {γ : ℝ} (hγ : 1 ≤ γ) :
    ∃ C > 0, ∀ {T : ℝ} (hT : 0 < T) {N_x N_t K_x K_t : ℕ}
      (hKx : 2 ≤ K_x) (hKt : 2 ≤ K_t), N_x + 1 = r * K_x → N_t + 1 = r * K_t →
      waveMeshSize N_x N_t r T ≤
        γ * min ((r : ℝ) / ((N_x : ℝ) + 1)) ((r : ℝ) * T / ((N_t : ℝ) + 1)) →
      ∀ (u : TauCeti.Wkp volume (waveSpaceTimeDomain T) ⊤ (r + 2))
        (u_fn : EuclideanSpace ℝ (Fin 3) → ℝ),
        ContinuousOn u_fn
          (closure (waveSpaceTimeDomain T : Set (EuclideanSpace ℝ (Fin 3)))) →
        (TauCeti.Wkp.value (r + 2) u : EuclideanSpace ℝ (Fin 3) → ℝ)
          =ᵐ[volume.restrict (waveSpaceTimeDomain T : Set (EuclideanSpace ℝ (Fin 3)))] u_fn →
        let _instQ : IsFiniteMeasure
            (volume.restrict (waveSpaceTimeDomain T : Set (EuclideanSpace ℝ (Fin 3)))) :=
          ⟨by rw [Measure.restrict_apply_univ, volume_waveSpaceTimeDomain hT.le]
              exact ENNReal.ofReal_lt_top⟩
        FiniteElement.recoveredGradientErrorNorm (waveSpaceTimeDomain T)
          (TauCeti.W1p.ofExponentLE (p := 2) (q := ⊤) le_top (TauCeti.Wkp.firstOrder (r + 1) u))
          (wavePPR hT K_x K_t r hKx hKt hr (fun i j n ↦ u_fn (waveGridPoint N_x N_t T i j n))) ≤
          C * √T * (waveMeshSize N_x N_t r T) ^ (r + 1) *
            ‖TauCeti.Wkp.iteratedGradient (r + 1) u‖ := by
  obtain ⟨C, hC, hcons⟩ := paperPPR_consistency_wkpTop (d := 3) (by decide) hr hγ
  refine ⟨C, hC, fun {T} hT {N_x N_t K_x K_t} hKx hKt hdiv_x hdiv_t hcfl u u_fn hu_cont
      hu_ae ↦ ?_⟩
  intro _instQ
  have hbar := (hasBoundedAspectRatio_waveMesh_iff hT (by omega : 1 ≤ K_x) (by omega : 1 ≤ K_t)
    hr hdiv_x hdiv_t).mpr ⟨lt_of_lt_of_le zero_lt_one hγ, hcfl⟩
  have hvolT : (∏ k : Fin 3, ((![1, 1, T] : Fin 3 → ℝ) k - (0 : Fin 3 → ℝ) k)) ^ ((1 : ℝ) / 2) =
      √T := by
    rw [Fin.prod_univ_three, ← Real.sqrt_eq_rpow]; simp
  have hppr : wavePPR hT K_x K_t r hKx hKt hr
      (fun i j n ↦ u_fn (waveGridPoint N_x N_t T i j n)) =
      FiniteElement.cartesianPPRToLpLM (0 : Fin 3 → ℝ) ![1, 1, T] ![K_x, K_x, K_t] r
        (waveSpaceTimeDomain_side_lt hT) (fun k ↦ by fin_cases k <;> assumption) hr
        (fun ν ↦ u_fn (FiniteElement.cartesianNode 0 ![1, 1, T] ![K_x, K_x, K_t] r ν)) := by
    dsimp [wavePPR]; congr 1; ext ν; rw [cartesianNode_eq_waveGridPoint T hdiv_x hdiv_t ν]
  rw [hppr]
  have hbd := hcons (waveSpaceTimeDomain_side_lt hT) (fun k ↦ by fin_cases k <;> assumption) hbar
    u u_fn hu_cont hu_ae
  rwa [hvolT, cartesianMeshSize_eq_waveMeshSize (by omega : 1 ≤ K_x) (by omega : 1 ≤ K_t)
    hr hdiv_x hdiv_t] at hbd

end ConcreteBindings

end Papers.arxiv_2601_11308
end
