module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoni López-Martínez, Quentin Menet,
   "Expansive operators on Fréchet spaces without continuous norm", arXiv:2610.19954,
   https://arxiv.org/abs/2610.19954. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_19954.Basic
public import Mathlib.Data.ENat.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Instances.ENat

import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Valuation and Finite-Dimensional Complement Decomposition on `ω`

This module formalizes the valuation `valVec` and `valSubmodule` on `ω = ℕ → 𝕜`, the series
convergence criterion for sequences whose valuation tends to `∞`, the metric valuation bound, and
Proposition 2.1 (`\label{Pro:F_n+E_n}`) of Antoni López-Martínez and Quentin Menet, *Expansive
operators on Fréchet spaces without continuous norm* (`arXiv:2610.19954`).

## Main declarations

- `Papers.arxiv_2610_19954.valVec`, `Papers.arxiv_2610_19954.valSubmodule`: valuation of
  vectors and submodules in `ω = ℕ → 𝕜` taking values in `ℕ∞`.
- `Papers.arxiv_2610_19954.frechetDist_le_of_lt_valVec`: metric upper bound
  `d(x, 0) ≤ (1 / 2) ^ (k + 1)` when `k < valVec x`.
- `Papers.arxiv_2610_19954.hasSum_of_tendsto_valVec_top`,
  `Papers.arxiv_2610_19954.summable_of_tendsto_valVec_top`,
  `Papers.arxiv_2610_19954.tsum_mem_of_isClosed`: unconditional series convergence in `ω` when
  `valVec (f n) → ⊤`.
- `Papers.arxiv_2610_19954.exists_finDim_compl_seq_of_antitone_finiteCodim`: Proposition 2.1
  (`\label{Pro:F_n+E_n}`), decomposing a closed subspace `M ≤ ω` along a non-increasing sequence
  `(E_n)` of closed finite-codimensional subspaces via finite-dimensional complements `(F_n)` with
  `valSubmodule (F_n) → ⊤` and unique series expansions `x = ∑' n, f_n + e`.

## Source correspondence

Corresponds to Section 2 (`\label{Pro:F_n+E_n}` and surrounding preliminary results) of
`2026_10_14_arXiv_Expansivity_on_omega.tex`.
-/

@[expose] public section

namespace Papers.arxiv_2610_19954

open Filter Topology
open scoped NNReal ENat

section Valuation

variable {𝕜 : Type*} [Zero 𝕜]

/-- The valuation `val(x) ∈ ℕ∞` of a sequence `x : ℕ → 𝕜`: the least index `j : ℕ` with
`x j ≠ 0`, or `⊤` if `x = 0`. -/
noncomputable def valVec (x : ℕ → 𝕜) : ℕ∞ := by
  classical
  exact if h : ∃ j : ℕ, x j ≠ 0 then (Nat.find h : ℕ∞) else ⊤

/-- The valuation of the zero sequence is `⊤`. -/
@[simp]
lemma valVec_zero : valVec (0 : ℕ → 𝕜) = ⊤ := by
  classical
  simp [valVec]

/-- A sequence has valuation `⊤` if and only if it is the zero sequence. -/
@[simp, grind =]
lemma valVec_eq_top_iff {x : ℕ → 𝕜} : valVec x = ⊤ ↔ x = 0 := by
  classical
  unfold valVec
  split_ifs with h
  · simp only [ENat.natCast_ne_top, false_iff]
    obtain ⟨j, hj⟩ := h
    exact fun hx ↦ hj (congrFun hx j)
  · push Not at h
    exact iff_of_true rfl (funext h)

/-- A sequence has finite valuation (`≠ ⊤`) if and only if it is nonzero. -/
lemma valVec_ne_top_iff {x : ℕ → 𝕜} : valVec x ≠ ⊤ ↔ x ≠ 0 :=
  not_congr valVec_eq_top_iff

/-- `k < valVec x` if and only if `x j = 0` for all `j ≤ k`. -/
lemma lt_valVec_iff {k : ℕ} {x : ℕ → 𝕜} : (k : ℕ∞) < valVec x ↔ ∀ j ≤ k, x j = 0 := by
  classical
  unfold valVec
  split_ifs with h
  · rw [ENat.natCast_lt_natCast, Nat.lt_find_iff]
    exact forall₂_congr fun j _ ↦ Classical.not_not
  · push Not at h
    simp [h]

/-- `k ≤ valVec x` if and only if `x j = 0` for all `j < k`. -/
lemma le_valVec_iff {k : ℕ} {x : ℕ → 𝕜} : (k : ℕ∞) ≤ valVec x ↔ ∀ j < k, x j = 0 := by
  cases k with
  | zero => simp
  | succ k =>
    have h1 : (((k + 1 : ℕ) : ℕ∞) ≤ valVec x) ↔ ((k : ℕ∞) < valVec x) := by
      rw [Nat.cast_add, Nat.cast_one, ENat.add_one_le_iff (ENat.natCast_ne_top k)]
    rw [h1, lt_valVec_iff]
    exact ⟨fun h j hj ↦ h j (Nat.lt_succ_iff.mp hj), fun h j hj ↦ h j (Nat.lt_succ_of_le hj)⟩

/-- `valVec x = k` if and only if `x j = 0` for all `j < k` and `x k ≠ 0`. -/
lemma valVec_eq_coe_iff {k : ℕ} {x : ℕ → 𝕜} :
    valVec x = (k : ℕ∞) ↔ (∀ j < k, x j = 0) ∧ x k ≠ 0 := by
  classical
  unfold valVec
  split_ifs with h
  · rw [ENat.natCast_inj, Nat.find_eq_iff]
    exact ⟨fun ⟨hk, hmin⟩ ↦ ⟨fun j hj ↦ Classical.not_not.mp (hmin j hj), hk⟩,
      fun ⟨h0, hk⟩ ↦ ⟨hk, fun j hj hne ↦ hne (h0 j hj)⟩⟩
  · push Not at h
    simp [h]

private lemma valVec_eq_of_zero_iff {G₁ G₂ : Type*} [Zero G₁] [Zero G₂]
    {x : ℕ → G₁} {y : ℕ → G₂} (h : ∀ j : ℕ, x j = 0 ↔ y j = 0) :
    valVec x = valVec y := by
  cases hy : valVec y with
  | top =>
    have hy0 : y = 0 := valVec_eq_top_iff.mp hy
    have hx0 : x = 0 := funext fun j ↦ (h j).mpr (congrFun hy0 j)
    rw [hx0, valVec_zero]
  | coe k =>
    obtain ⟨h0, hk⟩ := valVec_eq_coe_iff.mp hy
    exact valVec_eq_coe_iff.mpr ⟨fun j hj ↦ (h j).mpr (h0 j hj), fun hx ↦ hk ((h k).mp hx)⟩

/-- Valuation is invariant under negation. -/
@[simp]
lemma valVec_neg {G : Type*} [AddGroup G] (x : ℕ → G) : valVec (-x) = valVec x :=
  valVec_eq_of_zero_iff fun _ ↦ neg_eq_zero

/-- Ultrametric inequality for vector valuation: `min (valVec x) (valVec y) ≤ valVec (x + y)`. -/
lemma min_valVec_le_valVec_add {M : Type*} [AddMonoid M] (x y : ℕ → M) :
    min (valVec x) (valVec y) ≤ valVec (x + y) := by
  cases h : min (valVec x) (valVec y) with
  | top =>
    have hx : valVec x = ⊤ := top_le_iff.mp (h ▸ min_le_left _ _)
    have hy : valVec y = ⊤ := top_le_iff.mp (h ▸ min_le_right _ _)
    rw [valVec_eq_top_iff.mp hx, valVec_eq_top_iff.mp hy, add_zero, valVec_zero]
  | coe k =>
    rw [le_valVec_iff]
    intro j hj
    have hkx : (k : ℕ∞) ≤ valVec x := h ▸ min_le_left _ _
    have hky : (k : ℕ∞) ≤ valVec y := h ▸ min_le_right _ _
    simp [le_valVec_iff.mp hkx j hj, le_valVec_iff.mp hky j hj]

/-- Ultrametric inequality for subtraction: `min (valVec x) (valVec y) ≤ valVec (x - y)`. -/
lemma min_valVec_le_valVec_sub {G : Type*} [AddGroup G] (x y : ℕ → G) :
    min (valVec x) (valVec y) ≤ valVec (x - y) := by
  rw [sub_eq_add_neg, ← valVec_neg y]
  exact min_valVec_le_valVec_add x (-y)

end Valuation

section ValuationField

variable {𝕜 : Type*} [Field 𝕜]

/-- Scaling by a nonzero scalar preserves vector valuation. -/
@[simp]
lemma valVec_smul {c : 𝕜} (hc : c ≠ 0) (x : ℕ → 𝕜) : valVec (c • x) = valVec x :=
  valVec_eq_of_zero_iff fun j ↦ by simp [hc]

/-- The valuation `val(M) ∈ ℕ∞` of a submodule `M ≤ ω`, defined as `⨅ x : M, valVec x`. -/
noncomputable def valSubmodule (M : Submodule 𝕜 (ℕ → 𝕜)) : ℕ∞ :=
  ⨅ x : M, valVec (x : ℕ → 𝕜)

/-- The valuation of the zero submodule is `⊤`. -/
@[simp]
lemma valSubmodule_bot : valSubmodule (⊥ : Submodule 𝕜 (ℕ → 𝕜)) = ⊤ := by
  rw [valSubmodule]
  refine eq_top_iff.mpr (le_iInf fun ⟨x, hx⟩ ↦ ?_)
  rw [Submodule.mem_bot] at hx
  simp [hx]

/-- A submodule of `ω` has valuation `⊤` if and only if it is `⊥`. -/
@[simp, grind =]
lemma valSubmodule_eq_top_iff {M : Submodule 𝕜 (ℕ → 𝕜)} : valSubmodule M = ⊤ ↔ M = ⊥ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ valSubmodule_bot⟩
  rw [Submodule.eq_bot_iff]
  intro x hx
  have h1 : valVec x = ⊤ := eq_top_iff.mpr (h ▸ iInf_le (fun y : M ↦ valVec (y : ℕ → 𝕜)) ⟨x, hx⟩)
  exact valVec_eq_top_iff.mp h1

/-- Every element of `M` has valuation at least `valSubmodule M`. -/
lemma valSubmodule_le_valVec {M : Submodule 𝕜 (ℕ → 𝕜)} {x : ℕ → 𝕜} (hx : x ∈ M) :
    valSubmodule M ≤ valVec x :=
  iInf_le (fun y : M ↦ valVec (y : ℕ → 𝕜)) ⟨x, hx⟩

/-- `k ≤ valSubmodule M` if and only if every `x ∈ M` vanishes below `k`. -/
lemma le_valSubmodule_iff {k : ℕ} {M : Submodule 𝕜 (ℕ → 𝕜)} :
    (k : ℕ∞) ≤ valSubmodule M ↔ ∀ x ∈ M, ∀ j < k, x j = 0 := by
  simp only [valSubmodule, le_iInf_iff, Subtype.forall, le_valVec_iff]

/-- Larger submodules have smaller or equal valuation (`Antitone valSubmodule`). -/
lemma antitone_valSubmodule : Antitone (valSubmodule : Submodule 𝕜 (ℕ → 𝕜) → ℕ∞) := by
  intro M N hMN
  refine le_iInf fun x ↦ ?_
  exact valSubmodule_le_valVec (hMN x.2)

/-- Every nontrivial submodule `M ≠ ⊥` of `ω` contains a vector whose valuation equals
`valSubmodule M`. -/
lemma exists_mem_valVec_eq_valSubmodule {M : Submodule 𝕜 (ℕ → 𝕜)} (hM : M ≠ ⊥) :
    ∃ x ∈ M, valVec x = valSubmodule M := by
  by_contra! hne
  have hlt : ∀ x : M, valSubmodule M < valVec (x : ℕ → 𝕜) := fun x ↦
    lt_of_le_of_ne (valSubmodule_le_valVec x.2) (hne x x.2).symm
  cases hv : valSubmodule M with
  | top => exact hM (valSubmodule_eq_top_iff.mp hv)
  | coe k =>
    have hsucc : ((k + 1 : ℕ) : ℕ∞) ≤ valSubmodule M := by
      refine le_iInf fun x ↦ ?_
      have hkx := hlt x
      rw [hv] at hkx
      rw [Nat.cast_add, Nat.cast_one, ENat.add_one_le_iff (ENat.natCast_ne_top k)]
      exact hkx
    rw [hv, Nat.cast_add, Nat.cast_one] at hsucc
    exact not_le_of_gt (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self k)) hsucc

end ValuationField

section MetricAndSeries

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- **Section 2 Observation 1**: if `k < valVec x`, then `d(x, 0) ≤ (1 / 2) ^ (k + 1)` in the
canonical Fréchet metric on `ω = ℕ → 𝕜`. -/
theorem frechetDist_le_of_lt_valVec {k : ℕ} {x : ℕ → 𝕜} (hx : (k : ℕ∞) < valVec x) :
    frechetDist (omegaSeminorm 𝕜) x 0 ≤ (1 / 2 : ℝ) ^ (k + 1) := by
  have hle := frechetDist_le_of_forall_lt_le (omegaSeminorm 𝕜) x (k + 1) le_rfl fun m hm ↦ by
    rw [omegaSeminorm_apply_le_iff 𝕜 le_rfl]
    intro j hj
    have hj_le : j ≤ k := by omega
    rw [lt_valVec_iff.mp hx j hj_le, norm_zero]
  simpa only [zero_add] using hle

/-- **Section 2 Series Convergence Criterion**: if `valVec (f n) → ⊤` as `n → ∞`, then `f` is
summable in `ω = ℕ → 𝕜` (in fact, every coordinate sequence `n ↦ f n j` is eventually zero). -/
theorem hasSum_of_tendsto_valVec_top {f : ℕ → (ℕ → 𝕜)}
    (hf : Tendsto (fun n : ℕ ↦ valVec (f n)) atTop (𝓝 ⊤)) :
    HasSum f (fun j : ℕ ↦ ∑' n : ℕ, f n j) := by
  rw [Pi.hasSum]
  intro j
  have hev : ∀ᶠ n : ℕ in atTop, (j : ℕ∞) < valVec (f n) :=
    (ENat.tendsto_nhds_top_iff_natCast_lt.mp hf) j
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  have hzero : ∀ n : ℕ, n ∉ Finset.range N → f n j = 0 := by
    intro n hn
    rw [Finset.mem_range, not_lt] at hn
    exact lt_valVec_iff.mp (hN n hn) j le_rfl
  have htsum : (∑' n : ℕ, f n j) = ∑ n ∈ Finset.range N, f n j :=
    tsum_eq_sum hzero
  rw [htsum]
  exact hasSum_sum_of_ne_finset_zero hzero

/-- Summability in `ω = ℕ → 𝕜` whenever `valVec (f n) → ⊤`. -/
theorem summable_of_tendsto_valVec_top {f : ℕ → (ℕ → 𝕜)}
    (hf : Tendsto (fun n : ℕ ↦ valVec (f n)) atTop (𝓝 ⊤)) :
    Summable f :=
  ⟨_, hasSum_of_tendsto_valVec_top hf⟩

/-- Any closed submodule of `ω = ℕ → 𝕜` contains the sum of a summable sequence of its elements. -/
theorem tsum_mem_of_isClosed {M : Submodule 𝕜 (ℕ → 𝕜)} (hM : IsClosed (M : Set (ℕ → 𝕜)))
    {f : ℕ → (ℕ → 𝕜)} (hf : Summable f) (hfM : ∀ n : ℕ, f n ∈ M) :
    (∑' n : ℕ, f n) ∈ M := by
  refine hM.mem_of_tendsto hf.hasSum.tendsto_sum_nat (Eventually.of_forall fun s ↦ ?_)
  exact Submodule.sum_mem M fun n _ ↦ hfM n

/-- If `k ≤ valVec (f n)` for all `n` and `f` is summable in `ω = ℕ → 𝕜`, then
`k ≤ valVec (∑' n, f n)`. -/
theorem le_valVec_tsum {k : ℕ} {f : ℕ → (ℕ → 𝕜)} (hf : Summable f)
    (hk : ∀ n : ℕ, (k : ℕ∞) ≤ valVec (f n)) :
    (k : ℕ∞) ≤ valVec (∑' n : ℕ, f n) := by
  rw [le_valVec_iff]
  intro j hj
  have hcoord : HasSum (fun n : ℕ ↦ f n j) ((∑' n : ℕ, f n) j) :=
    (Pi.hasSum.mp hf.hasSum) j
  have hzero : (fun n : ℕ ↦ f n j) = 0 := funext fun n ↦ le_valVec_iff.mp (hk n) j hj
  rw [hzero] at hcoord
  exact hcoord.unique hasSum_zero

end MetricAndSeries

section FiniteCodimDecomposition

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

private def IsComplChain (E' F : ℕ → Submodule 𝕜 (ℕ → 𝕜)) : Prop :=
  (∀ n : ℕ, FiniteDimensional 𝕜 (F n)) ∧ (∀ n : ℕ, F n ≤ E' n) ∧
    (∀ n : ℕ, F n ⊔ E' (n + 1) = E' n) ∧ (∀ n : ℕ, Disjoint (F n) (E' (n + 1)))

private lemma exists_complChain {E' : ℕ → Submodule 𝕜 (ℕ → 𝕜)}
    (hE'_anti : Antitone E')
    (hE'_cofin : ∀ n : ℕ, FiniteDimensional 𝕜 (E' n ⧸ (E' (n + 1)).comap (E' n).subtype)) :
    ∃ F : ℕ → Submodule 𝕜 (ℕ → 𝕜), IsComplChain E' F := by
  have hex : ∀ n : ℕ, ∃ V : Submodule 𝕜 (ℕ → 𝕜),
      FiniteDimensional 𝕜 V ∧ V ≤ E' n ∧ V ⊔ E' (n + 1) = E' n ∧ Disjoint V (E' (n + 1)) := by
    intro n
    let S : Submodule 𝕜 (E' n) := (E' (n + 1)).comap (E' n).subtype
    obtain ⟨C, hCS⟩ := S.exists_isCompl
    have hfinC : FiniteDimensional 𝕜 C :=
      (S.quotientEquivOfIsCompl C hCS).finiteDimensional
    let V : Submodule 𝕜 (ℕ → 𝕜) := C.map (E' n).subtype
    have hfinV : FiniteDimensional 𝕜 V :=
      (Submodule.equivMapOfInjective (E' n).subtype Subtype.coe_injective C).finiteDimensional
    have hV_le : V ≤ E' n := Submodule.map_subtype_le (E' n) C
    have hsup : V ⊔ E' (n + 1) = E' n := by
      refine le_antisymm (sup_le hV_le (hE'_anti (Nat.le_succ n))) fun x hx ↦ ?_
      have hdecomp : (⟨x, hx⟩ : E' n) ∈ C ⊔ S := by
        rw [hCS.symm.sup_eq_top]
        exact Submodule.mem_top
      rw [Submodule.mem_sup] at hdecomp
      obtain ⟨c, hc, s, hs, hcs⟩ := hdecomp
      have hval : (c : ℕ → 𝕜) + (s : ℕ → 𝕜) = x := congrArg Subtype.val hcs
      rw [← hval]
      exact Submodule.add_mem_sup (Submodule.mem_map_of_mem hc) hs
    have hdisj : Disjoint V (E' (n + 1)) := by
      rw [Submodule.disjoint_def]
      intro x hxV hxE
      obtain ⟨c, hc, rfl⟩ := hxV
      have hcS : c ∈ S := hxE
      have h0 : c = 0 := Submodule.disjoint_def.mp hCS.symm.disjoint c hc hcS
      simp [h0]
    exact ⟨V, hfinV, hV_le, hsup, hdisj⟩
  choose F hfin hle hsup hdisj using hex
  exact ⟨F, hfin, hle, hsup, hdisj⟩

private lemma elevate_step {E₀ E₁ V : Submodule 𝕜 (ℕ → 𝕜)} (hE₁_le : E₁ ≤ E₀)
    (hfinV : FiniteDimensional 𝕜 V) (hV_le : V ≤ E₀) (hsup : V ⊔ E₁ = E₀) (hdisj : Disjoint V E₁)
    {k : ℕ} (hkV : (k : ℕ∞) ≤ valSubmodule V) {w : ℕ → 𝕜} (hwE : w ∈ E₁)
    (hw_val : valVec w = (k : ℕ∞)) :
    ∃ V' : Submodule 𝕜 (ℕ → 𝕜),
      FiniteDimensional 𝕜 V' ∧ V' ≤ E₀ ∧ V' ⊔ E₁ = E₀ ∧ Disjoint V' E₁ ∧
      ((k + 1 : ℕ) : ℕ∞) ≤ valSubmodule V' := by
  let φ : V →ₗ[𝕜] 𝕜 := (LinearMap.proj k).comp V.subtype
  by_cases hφ0 : φ = 0
  · refine ⟨V, hfinV, hV_le, hsup, hdisj, ?_⟩
    rw [le_valSubmodule_iff]
    intro x hx j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact le_valSubmodule_iff.mp hkV x hx j hlt
    · have h0 := DFunLike.congr_fun hφ0 ⟨x, hx⟩
      simpa [φ] using h0
  · have hex : ∃ v : V, φ v ≠ 0 := by
      by_contra! hall
      exact hφ0 (LinearMap.ext hall)
    obtain ⟨v₁, hv₁⟩ := hex
    let v₀ : V := (φ v₁)⁻¹ • v₁
    have hv₀_k : v₀.1 k = 1 := by
      have h1 : φ v₀ = 1 := by
        simp only [v₀, map_smul, smul_eq_mul]
        exact inv_mul_cancel₀ hv₁
      simpa [φ] using h1
    let K : Submodule 𝕜 (ℕ → 𝕜) := (LinearMap.ker φ).map V.subtype
    have hK_le_V : K ≤ V := Submodule.map_subtype_le V _
    have hfinK : FiniteDimensional 𝕜 K := Submodule.finiteDimensional_of_le hK_le_V
    have hwk_ne : w k ≠ 0 := (valVec_eq_coe_iff.mp hw_val).2
    let α : 𝕜 := (w k)⁻¹
    let v₀' : ℕ → 𝕜 := v₀.1 - α • w
    let V' : Submodule 𝕜 (ℕ → 𝕜) := Submodule.span 𝕜 {v₀'} ⊔ K
    have hv₀'_mem_E₀ : v₀' ∈ E₀ := E₀.sub_mem (hV_le v₀.2) (E₀.smul_mem α (hE₁_le hwE))
    have hV'_le : V' ≤ E₀ := sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hv₀'_mem_E₀)
      (hK_le_V.trans hV_le)
    have hfin_span : FiniteDimensional 𝕜 (Submodule.span 𝕜 ({v₀'} : Set (ℕ → 𝕜))) :=
      FiniteDimensional.span_of_finite 𝕜 (Set.finite_singleton v₀')
    have hfinV' : FiniteDimensional 𝕜 V' := Submodule.finiteDimensional_sup _ _
    have hV'_val : ((k + 1 : ℕ) : ℕ∞) ≤ valSubmodule V' := by
      rw [le_valSubmodule_iff]
      intro z hz j hj
      rw [Submodule.mem_sup] at hz
      obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := hz
      rw [Submodule.mem_span_singleton] at hy₁
      obtain ⟨c, rfl⟩ := hy₁
      obtain ⟨u, huK, rfl⟩ := hy₂
      have hu_k : u.1 k = 0 := by simpa [φ] using huK
      have hv₀_lt : ∀ i < k, v₀.1 i = 0 := le_valSubmodule_iff.mp hkV v₀.1 v₀.2
      have hw_lt : ∀ i < k, w i = 0 := (valVec_eq_coe_iff.mp hw_val).1
      have hu_lt : ∀ i < k, u.1 i = 0 := le_valSubmodule_iff.mp hkV u.1 u.2
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · simp [v₀', hv₀_lt j hlt, hw_lt j hlt, hu_lt j hlt]
      · simp [v₀', α, hv₀_k, inv_mul_cancel₀ hwk_ne, hu_k]
    have hsup' : V' ⊔ E₁ = E₀ := by
      refine le_antisymm (sup_le hV'_le hE₁_le) fun x hx ↦ ?_
      have hx_mem : x ∈ V ⊔ E₁ := hsup.symm ▸ hx
      rw [Submodule.mem_sup] at hx_mem
      obtain ⟨v, hv, e, he, rfl⟩ := hx_mem
      let c : 𝕜 := v k
      let u : V := ⟨v, hv⟩ - c • v₀
      have huK : u ∈ LinearMap.ker φ := by
        rw [LinearMap.mem_ker]
        simp [u, φ, c, hv₀_k]
      have hv_decomp : v = c • v₀.1 + u.1 := by
        simp [u]
      have hdecomp : v + e = (c • v₀' + u.1) + (e + (c * α) • w) := by
        rw [hv_decomp]
        dsimp only [v₀']
        rw [smul_sub, smul_smul]
        abel
      rw [hdecomp]
      refine Submodule.add_mem_sup ?_ (E₁.add_mem he (E₁.smul_mem (c * α) hwE))
      exact Submodule.add_mem_sup (Submodule.mem_span_singleton.mpr ⟨c, rfl⟩)
        (Submodule.mem_map_of_mem huK)
    have hdisj' : Disjoint V' E₁ := by
      rw [Submodule.disjoint_def]
      intro z hzV' hzE
      rw [Submodule.mem_sup] at hzV'
      obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := hzV'
      rw [Submodule.mem_span_singleton] at hy₁
      obtain ⟨c, rfl⟩ := hy₁
      obtain ⟨u, huK, rfl⟩ := hy₂
      have hu_k : u.1 k = 0 := by simpa [φ] using huK
      have hcomb_V : c • v₀.1 + u.1 ∈ V := V.add_mem (V.smul_mem c v₀.2) u.2
      have hcomb_E : c • v₀.1 + u.1 ∈ E₁ := by
        have heq : c • v₀.1 + u.1 = (c • v₀' + u.1) + (c * α) • w := by
          dsimp only [v₀']
          rw [smul_sub, smul_smul]
          abel
        rw [heq]
        exact E₁.add_mem hzE (E₁.smul_mem (c * α) hwE)
      have hcomb0 : c • v₀.1 + u.1 = 0 := Submodule.disjoint_def.mp hdisj _ hcomb_V hcomb_E
      have hc0 : c = 0 := by
        have hk0 := congrFun hcomb0 k
        simpa [hv₀_k, hu_k] using hk0
      simpa [hc0] using hcomb0
    exact ⟨V', hfinV', hV'_le, hsup', hdisj', hV'_val⟩

private lemma upgrade_complChain {E' : ℕ → Submodule 𝕜 (ℕ → 𝕜)} (hE'_anti : Antitone E')
    {F : ℕ → Submodule 𝕜 (ℕ → 𝕜)} (hF : IsComplChain E' F) (N k : ℕ)
    (hk : ∀ n ≥ N, (k : ℕ∞) ≤ valSubmodule (F n)) :
    ∃ (F' : ℕ → Submodule 𝕜 (ℕ → 𝕜)) (N' : ℕ),
      IsComplChain E' F' ∧ N < N' ∧ (∀ n ≤ N, F' n = F n) ∧
      (∀ n ≥ N', ((k + 1 : ℕ) : ℕ∞) ≤ valSubmodule (F' n)) ∧
      (∀ n : ℕ, F' n = F n ∨ (N < n ∧ ((k + 1 : ℕ) : ℕ∞) ≤ valSubmodule (F' n))) := by
  classical
  let S : Set ℕ := {n : ℕ | N < n ∧ valSubmodule (F n) = (k : ℕ∞)}
  by_cases hfin : S.Finite
  · let N' : ℕ := hfin.toFinset.sup id + N + 1
    refine ⟨F, N', hF, by omega, fun _ _ ↦ rfl, fun n hn ↦ ?_, fun _ ↦ Or.inl rfl⟩
    have hn_gt : N < n := by omega
    have hnotS : n ∉ S := by
      intro hnS
      have hle : n ≤ hfin.toFinset.sup id :=
        Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hnS)
      omega
    have hne_k : valSubmodule (F n) ≠ (k : ℕ∞) := fun heq ↦ hnotS ⟨hn_gt, heq⟩
    have hge_k : (k : ℕ∞) ≤ valSubmodule (F n) := hk n hn_gt.le
    have hgt_k : (k : ℕ∞) < valSubmodule (F n) := lt_of_le_of_ne hge_k hne_k.symm
    rw [Nat.cast_add, Nat.cast_one, ENat.add_one_le_iff (ENat.natCast_ne_top k)]
    exact hgt_k
  · have hstep_ex : ∀ {n : ℕ}, N + 1 ≤ n → ∃ V' : Submodule 𝕜 (ℕ → 𝕜),
        FiniteDimensional 𝕜 V' ∧ V' ≤ E' n ∧ V' ⊔ E' (n + 1) = E' n ∧ Disjoint V' (E' (n + 1)) ∧
        ((k + 1 : ℕ) : ℕ∞) ≤ valSubmodule V' := by
      intro n hn
      obtain ⟨m, hmS, hnm⟩ := (Set.not_finite.mp hfin).exists_gt n
      have hFm_ne : F m ≠ ⊥ := by
        intro hbot
        have htop : valSubmodule (F m) = ⊤ := valSubmodule_eq_top_iff.mpr hbot
        rw [hmS.2] at htop
        exact ENat.natCast_ne_top k htop
      obtain ⟨w, hwFm, hw_val⟩ := exists_mem_valVec_eq_valSubmodule hFm_ne
      have hwE : w ∈ E' (n + 1) :=
        hE'_anti (Nat.succ_le_of_lt hnm) (hF.2.1 m hwFm)
      exact elevate_step (hE'_anti (Nat.le_succ n)) (hF.1 n) (hF.2.1 n)
        (hF.2.2.1 n) (hF.2.2.2 n) (hk n (by omega)) hwE (hw_val.trans hmS.2)
    let F' : ℕ → Submodule 𝕜 (ℕ → 𝕜) := fun n ↦
      if hn : N + 1 ≤ n then (hstep_ex hn).choose else F n
    have hF'_pos : ∀ {n : ℕ} (hn : N + 1 ≤ n), F' n = (hstep_ex hn).choose := fun hn ↦ by
      dsimp only [F']; split_ifs; rfl
    have hF'_neg : ∀ {n : ℕ}, ¬ N + 1 ≤ n → F' n = F n := fun hn ↦ by
      dsimp only [F']; split_ifs; rfl
    have hF'_chain : IsComplChain E' F' := by
      refine ⟨fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_⟩
      · by_cases hn : N + 1 ≤ n
        · rw [hF'_pos hn]; exact (hstep_ex hn).choose_spec.1
        · rw [hF'_neg hn]; exact hF.1 n
      · by_cases hn : N + 1 ≤ n
        · rw [hF'_pos hn]; exact (hstep_ex hn).choose_spec.2.1
        · rw [hF'_neg hn]; exact hF.2.1 n
      · by_cases hn : N + 1 ≤ n
        · rw [hF'_pos hn]; exact (hstep_ex hn).choose_spec.2.2.1
        · rw [hF'_neg hn]; exact hF.2.2.1 n
      · by_cases hn : N + 1 ≤ n
        · rw [hF'_pos hn]; exact (hstep_ex hn).choose_spec.2.2.2.1
        · rw [hF'_neg hn]; exact hF.2.2.2 n
    refine ⟨F', N + 1, hF'_chain, Nat.lt_succ_self N, fun n hn ↦ ?_, fun n hn ↦ ?_, fun n ↦ ?_⟩
    · exact hF'_neg (by omega)
    · rw [hF'_pos hn]; exact (hstep_ex hn).choose_spec.2.2.2.2
    · by_cases hlt : N + 1 ≤ n
      · rw [hF'_pos hlt]
        exact Or.inr ⟨Nat.lt_of_succ_le hlt, (hstep_ex hlt).choose_spec.2.2.2.2⟩
      · exact Or.inl (hF'_neg hlt)

/-- **Proposition 2.1 (`\label{Pro:F_n+E_n}`)**: for any closed subspace `M ≤ ω` and any
non-increasing sequence `(E_n)_{n ≥ 0}` of closed subspaces of finite codimension in `M`, there
exists a sequence `(F_n)_{n ≥ 0}` of finite-dimensional subspaces of `M` such that:
1. `M = F_0 ⊕ E_0` and `E_n = F_{n+1} ⊕ E_{n+1}` for all `n : ℕ`;
2. `valSubmodule (F_n) → ⊤` as `n → ∞`, hence `∑' n, f_n` converges in `ω` whenever `f_n ∈ F_n`;
3. every `x ∈ M` decomposes uniquely as `x = (∑' n, f_n) + e` with `f_n ∈ F_n` and
   `e ∈ ⨅ n, E_n`. -/
theorem exists_finDim_compl_seq_of_antitone_finiteCodim
    (M : Submodule 𝕜 (ℕ → 𝕜)) (hM_closed : IsClosed (M : Set (ℕ → 𝕜)))
    (E : ℕ → Submodule 𝕜 (ℕ → 𝕜)) (hE_le : ∀ n : ℕ, E n ≤ M) (hE_anti : Antitone E)
    (hE_closed : ∀ n : ℕ, IsClosed (E n : Set (ℕ → 𝕜)))
    (hE_cofin : ∀ n : ℕ, FiniteDimensional 𝕜 (M ⧸ (E n).comap M.subtype)) :
    ∃ F : ℕ → Submodule 𝕜 (ℕ → 𝕜),
      (∀ n : ℕ, FiniteDimensional 𝕜 (F n)) ∧
      (F 0 ≤ M ∧ F 0 ⊔ E 0 = M ∧ Disjoint (F 0) (E 0)) ∧
      (∀ n : ℕ, F (n + 1) ≤ E n ∧ F (n + 1) ⊔ E (n + 1) = E n ∧ Disjoint (F (n + 1)) (E (n + 1))) ∧
      Tendsto (fun n : ℕ ↦ valSubmodule (F n)) atTop (𝓝 ⊤) ∧
      (∀ x ∈ M, ∃! p : (∀ n : ℕ, F n) × ↥(⨅ n : ℕ, E n),
        x = (∑' n : ℕ, (p.1 n : ℕ → 𝕜)) + (p.2 : ℕ → 𝕜)) := by
  let E' : ℕ → Submodule 𝕜 (ℕ → 𝕜) := fun n ↦ match n with | 0 => M | m + 1 => E m
  have hE'_anti : Antitone E' := by
    refine antitone_nat_of_succ_le fun n ↦ ?_
    cases n with
    | zero => exact hE_le 0
    | succ m => exact hE_anti (Nat.le_succ m)
  have hE'_closed : ∀ n : ℕ, IsClosed (E' n : Set (ℕ → 𝕜)) := fun n ↦ by
    cases n with
    | zero => exact hM_closed
    | succ m => exact hE_closed m
  have hE'_cofin : ∀ n : ℕ, FiniteDimensional 𝕜 (E' n ⧸ (E' (n + 1)).comap (E' n).subtype) := by
    intro n
    cases n with
    | zero => exact hE_cofin 0
    | succ m =>
      let φ : E m ⧸ (E (m + 1)).comap (E m).subtype →ₗ[𝕜] M ⧸ (E (m + 1)).comap M.subtype :=
        Submodule.mapQ ((E (m + 1)).comap (E m).subtype) ((E (m + 1)).comap M.subtype)
          (Submodule.inclusion (hE_le m)) (fun x hx ↦ hx)
      have hφ_inj : Function.Injective φ := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro q hq
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
        have hq' : ((E (m + 1)).comap M.subtype).mkQ (Submodule.inclusion (hE_le m) x) = 0 := hq
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hq'
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact hq'
      have := hE_cofin (m + 1)
      exact FiniteDimensional.of_injective φ hφ_inj
  obtain ⟨F₀, hF₀⟩ := exists_complChain hE'_anti hE'_cofin
  let StepType (k : ℕ) :=
    { p : (ℕ → Submodule 𝕜 (ℕ → 𝕜)) × ℕ //
      IsComplChain E' p.1 ∧ ∀ n ≥ p.2, (k : ℕ∞) ≤ valSubmodule (p.1 n) }
  let hstep : ∀ k : ℕ, StepType k → StepType (k + 1) := fun k st ↦
    let up := upgrade_complChain hE'_anti st.2.1 st.1.2 k st.2.2
    ⟨⟨up.choose, up.choose_spec.choose⟩,
      up.choose_spec.choose_spec.1, up.choose_spec.choose_spec.2.2.2.1⟩
  let seq : ∀ k : ℕ, StepType k := Nat.rec ⟨⟨F₀, 0⟩, hF₀, fun _ _ ↦ by simp⟩ hstep
  have hN_lt : ∀ k : ℕ, (seq k).1.2 < (seq (k + 1)).1.2 := fun k ↦ by
    change (seq k).1.2 < (hstep k (seq k)).1.2
    dsimp only [hstep]
    exact (upgrade_complChain hE'_anti (seq k).2.1
      (seq k).1.2 k (seq k).2.2).choose_spec.choose_spec.2.1
  have hF_step_prop : ∀ k n : ℕ,
      (seq (k + 1)).1.1 n = (seq k).1.1 n ∨
        ((k + 1 : ℕ) : ℕ∞) ≤ valSubmodule ((seq (k + 1)).1.1 n) := fun k n ↦ by
    change (hstep k (seq k)).1.1 n = (seq k).1.1 n ∨ _
    dsimp only [hstep]
    have h := (upgrade_complChain hE'_anti (seq k).2.1
      (seq k).1.2 k (seq k).2.2).choose_spec.choose_spec.2.2.2.2 n
    exact h.imp id fun h2 ↦ h2.2
  have hN_mono : StrictMono (fun k : ℕ ↦ (seq k).1.2) := strictMono_nat_of_lt_succ hN_lt
  let F : ℕ → Submodule 𝕜 (ℕ → 𝕜) := fun n ↦ (seq n).1.1 n
  have hF_ge : ∀ k n : ℕ, (seq (k + 1)).1.2 ≤ n →
      ((k + 1 : ℕ) : ℕ∞) ≤ valSubmodule (F n) := by
    intro k n hn
    have hk1_le_n : k + 1 ≤ n := (hN_mono.id_le (k + 1)).trans hn
    have hinv : ∀ m : ℕ, k + 1 ≤ m →
        ((k + 1 : ℕ) : ℕ∞) ≤ valSubmodule ((seq m).1.1 n) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => exact (seq (k + 1)).2.2 n hn
      | succ m hm ih =>
        rcases hF_step_prop m n with heq | hval
        · rw [heq]; exact ih
        · have hle : ((k + 1 : ℕ) : ℕ∞) ≤ ((m + 1 : ℕ) : ℕ∞) := Nat.cast_le.mpr (by omega)
          exact hle.trans hval
    exact hinv n hk1_le_n
  have hF_tend : Tendsto (fun n : ℕ ↦ valSubmodule (F n)) atTop (𝓝 ⊤) := by
    rw [ENat.tendsto_nhds_top_iff_natCast_lt]
    intro k
    rw [Filter.eventually_atTop]
    refine ⟨(seq (k + 1)).1.2, fun n hn ↦ ?_⟩
    have hge := hF_ge k n hn
    rw [Nat.cast_add, Nat.cast_one, ENat.add_one_le_iff (ENat.natCast_ne_top k)] at hge
    exact hge
  have hF_summable : ∀ f : ∀ n : ℕ, F n, Summable (fun n : ℕ ↦ (f n : ℕ → 𝕜)) := by
    intro f
    refine summable_of_tendsto_valVec_top ?_
    rw [ENat.tendsto_nhds_top_iff_natCast_lt] at hF_tend ⊢
    intro k
    filter_upwards [hF_tend k] with n hn
    exact lt_of_lt_of_le hn (valSubmodule_le_valVec (f n).2)
  have hF_summable_shift : ∀ (g : ∀ n : ℕ, F n) (n : ℕ),
      Summable (fun k : ℕ ↦ (g (k + n) : ℕ → 𝕜)) := by
    intro g n
    refine summable_of_tendsto_valVec_top ?_
    rw [ENat.tendsto_nhds_top_iff_natCast_lt] at hF_tend ⊢
    intro k
    filter_upwards [(tendsto_add_atTop_nat n).eventually (hF_tend k)] with m hm
    exact lt_of_lt_of_le hm (valSubmodule_le_valVec (g (m + n)).2)
  refine ⟨F, fun n ↦ (seq n).2.1.1 n,
    ⟨(seq 0).2.1.2.1 0, (seq 0).2.1.2.2.1 0, (seq 0).2.1.2.2.2 0⟩,
    fun n ↦ ⟨(seq (n + 1)).2.1.2.1 (n + 1), (seq (n + 1)).2.1.2.2.1 (n + 1),
      (seq (n + 1)).2.1.2.2.2 (n + 1)⟩,
    hF_tend, fun x hx ↦ ?_⟩
  have hstep_decomp : ∀ (n : ℕ) (y : E' n),
      ∃ p : F n × E' (n + 1), (y : ℕ → 𝕜) = (p.1 : ℕ → 𝕜) + (p.2 : ℕ → 𝕜) := by
    intro n y
    have hy_mem : (y : ℕ → 𝕜) ∈ F n ⊔ E' (n + 1) := ((seq n).2.1.2.2.1 n).symm ▸ y.2
    rw [Submodule.mem_sup] at hy_mem
    obtain ⟨u, hu, v, hv, huv⟩ := hy_mem
    exact ⟨⟨⟨u, hu⟩, ⟨v, hv⟩⟩, huv.symm⟩
  let recSeq : ∀ n : ℕ, E' n × F n :=
    Nat.rec ⟨⟨x, hx⟩, (hstep_decomp 0 ⟨x, hx⟩).choose.1⟩ fun n prev ↦
      let nextE : E' (n + 1) := (hstep_decomp n prev.1).choose.2
      ⟨nextE, (hstep_decomp (n + 1) nextE).choose.1⟩
  let f : ∀ n : ℕ, F n := fun n ↦ (recSeq n).2
  let eSeq : ∀ n : ℕ, E' n := fun n ↦ (recSeq n).1
  have heSeq_succ : ∀ n : ℕ, (eSeq n : ℕ → 𝕜) = (f n : ℕ → 𝕜) + (eSeq (n + 1) : ℕ → 𝕜) := by
    intro n
    have hf_eq : f n = (hstep_decomp n (eSeq n)).choose.1 := by cases n <;> rfl
    have he_eq : eSeq (n + 1) = (hstep_decomp n (eSeq n)).choose.2 := rfl
    rw [hf_eq, he_eq]
    exact (hstep_decomp n (eSeq n)).choose_spec
  have hpart : ∀ n : ℕ, x = (∑ i ∈ Finset.range n, (f i : ℕ → 𝕜)) + (eSeq n : ℕ → 𝕜) := by
    intro n
    induction n with
    | zero => simp [eSeq, recSeq]
    | succ n ih =>
      rw [Finset.sum_range_succ, add_assoc, ← heSeq_succ n, ← ih]
  have hf_sum : Summable (fun n : ℕ ↦ (f n : ℕ → 𝕜)) := hF_summable f
  let s : ℕ → 𝕜 := ∑' n : ℕ, (f n : ℕ → 𝕜)
  let e : ℕ → 𝕜 := x - s
  have he_tend : Tendsto (fun n : ℕ ↦ (eSeq n : ℕ → 𝕜)) atTop (𝓝 e) := by
    have heq : (fun n : ℕ ↦ (eSeq n : ℕ → 𝕜)) =
        fun n : ℕ ↦ x - ∑ i ∈ Finset.range n, (f i : ℕ → 𝕜) := by
      funext n
      exact eq_sub_of_add_eq' (hpart n).symm
    rw [heq]
    exact tendsto_const_nhds.sub hf_sum.hasSum.tendsto_sum_nat
  have he_mem_E' : ∀ m : ℕ, e ∈ E' m := by
    intro m
    refine (hE'_closed m).mem_of_tendsto he_tend ?_
    rw [Filter.eventually_atTop]
    exact ⟨m, fun n hn ↦ hE'_anti hn (eSeq n).2⟩
  have he_mem_iInf : e ∈ ⨅ n : ℕ, E n := by
    rw [Submodule.mem_iInf]
    intro n
    exact he_mem_E' (n + 1)
  have htail_mem : ∀ (g : ∀ n : ℕ, F n) (e' : ℕ → 𝕜) (_he' : e' ∈ ⨅ n : ℕ, E n) (n : ℕ),
      (∑' k : ℕ, (g (k + n) : ℕ → 𝕜)) + e' ∈ E' n := by
    intro g e' he' n
    have htsum_mem : (∑' k : ℕ, (g (k + n) : ℕ → 𝕜)) ∈ E' n := by
      refine tsum_mem_of_isClosed (hE'_closed n) (hF_summable_shift g n) fun k ↦ ?_
      exact hE'_anti (Nat.le_add_left n k) ((seq (k + n)).2.1.2.1 (k + n) (g (k + n)).2)
    have he'_n : e' ∈ E' n := by
      rw [Submodule.mem_iInf] at he'
      cases n with
      | zero => exact hE_le 0 (he' 0)
      | succ m => exact he' m
    exact (E' n).add_mem htsum_mem he'_n
  refine ⟨⟨f, ⟨e, he_mem_iInf⟩⟩, ?_, ?_⟩
  · dsimp only [s, e]
    abel
  · rintro ⟨g, ⟨e', he'⟩⟩ hxeq
    have hg_eq : ∀ n : ℕ, g n = f n := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ m ihm =>
        cases m with
        | zero =>
          have h0g : x = (g 0 : ℕ → 𝕜) + ((∑' k : ℕ, (g (k + 1) : ℕ → 𝕜)) + e') := by
            have hs0 := ((hF_summable g).sum_add_tsum_nat_add 1).symm
            simp only [Finset.range_one, Finset.sum_singleton] at hs0
            rw [hxeq, hs0, add_assoc]
          have h0f : x = (f 0 : ℕ → 𝕜) + ((∑' k : ℕ, (f (k + 1) : ℕ → 𝕜)) + e) := by
            have hs0 := ((hF_summable f).sum_add_tsum_nat_add 1).symm
            simp only [Finset.range_one, Finset.sum_singleton] at hs0
            calc x = s + e := by dsimp [s, e]; abel
              _ = (f 0 : ℕ → 𝕜) + ((∑' k : ℕ, (f (k + 1) : ℕ → 𝕜)) + e) := by
                dsimp [s]; rw [hs0, add_assoc]
          have hdiff_F : (g 0 : ℕ → 𝕜) - (f 0 : ℕ → 𝕜) ∈ F 0 := (F 0).sub_mem (g 0).2 (f 0).2
          have hdiff_E : (g 0 : ℕ → 𝕜) - (f 0 : ℕ → 𝕜) ∈ E' 1 := by
            have heq : (g 0 : ℕ → 𝕜) - (f 0 : ℕ → 𝕜) =
                ((∑' k : ℕ, (f (k + 1) : ℕ → 𝕜)) + e) -
                  ((∑' k : ℕ, (g (k + 1) : ℕ → 𝕜)) + e') := by
              linear_combination h0g.symm.trans h0f
            rw [heq]
            exact (E' 1).sub_mem (htail_mem f e he_mem_iInf 1) (htail_mem g e' he' 1)
          have h0 : (g 0 : ℕ → 𝕜) - (f 0 : ℕ → 𝕜) = 0 :=
            Submodule.disjoint_def.mp ((seq 0).2.1.2.2.2 0) _ hdiff_F hdiff_E
          exact Subtype.ext (sub_eq_zero.mp h0)
        | succ m =>
          have hpref : (∑ i ∈ Finset.range (m + 1), (g i : ℕ → 𝕜)) =
              ∑ i ∈ Finset.range (m + 1), (f i : ℕ → 𝕜) :=
            Finset.sum_congr rfl fun i hi ↦
              congrArg Subtype.val (ihm i (Finset.mem_range.mp hi))
          have hmg : x = (∑ i ∈ Finset.range (m + 1), (g i : ℕ → 𝕜)) +
              ((g (m + 1) : ℕ → 𝕜) + ((∑' k : ℕ, (g (k + (m + 2)) : ℕ → 𝕜)) + e')) := by
            have hsm := ((hF_summable g).sum_add_tsum_nat_add (m + 2)).symm
            rw [Finset.sum_range_succ] at hsm
            rw [hxeq, hsm, add_assoc, add_assoc]
          have hmf : x = (∑ i ∈ Finset.range (m + 1), (f i : ℕ → 𝕜)) +
              ((f (m + 1) : ℕ → 𝕜) + ((∑' k : ℕ, (f (k + (m + 2)) : ℕ → 𝕜)) + e)) := by
            have hsm := ((hF_summable f).sum_add_tsum_nat_add (m + 2)).symm
            rw [Finset.sum_range_succ] at hsm
            calc x = s + e := by dsimp [s, e]; abel
              _ = (∑ i ∈ Finset.range (m + 1), (f i : ℕ → 𝕜)) +
                  ((f (m + 1) : ℕ → 𝕜) + ((∑' k : ℕ, (f (k + (m + 2)) : ℕ → 𝕜)) + e)) := by
                dsimp [s]; rw [hsm, add_assoc, add_assoc]
          have hdiff_F : (g (m + 1) : ℕ → 𝕜) - (f (m + 1) : ℕ → 𝕜) ∈ F (m + 1) :=
            (F (m + 1)).sub_mem (g (m + 1)).2 (f (m + 1)).2
          have hdiff_E : (g (m + 1) : ℕ → 𝕜) - (f (m + 1) : ℕ → 𝕜) ∈ E' (m + 2) := by
            have heq : (g (m + 1) : ℕ → 𝕜) - (f (m + 1) : ℕ → 𝕜) =
                ((∑' k : ℕ, (f (k + (m + 2)) : ℕ → 𝕜)) + e) -
                  ((∑' k : ℕ, (g (k + (m + 2)) : ℕ → 𝕜)) + e') := by
              rw [hpref] at hmg
              linear_combination hmg.symm.trans hmf
            rw [heq]
            exact (E' (m + 2)).sub_mem (htail_mem f e he_mem_iInf (m + 2))
              (htail_mem g e' he' (m + 2))
          have h0 : (g (m + 1) : ℕ → 𝕜) - (f (m + 1) : ℕ → 𝕜) = 0 :=
            Submodule.disjoint_def.mp ((seq (m + 1)).2.1.2.2.2 (m + 1)) _ hdiff_F hdiff_E
          exact Subtype.ext (sub_eq_zero.mp h0)
    have hg_fun : g = f := funext hg_eq
    subst hg_fun
    have he'_eq : e' = e := by
      dsimp [s, e]
      linear_combination hxeq.symm
    exact Prod.ext rfl (Subtype.ext he'_eq)

end FiniteCodimDecomposition

end Papers.arxiv_2610_19954
