module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan A. Aledo, Concepción Domínguez, Juan
   de Dios Jaime-Alcántara, Mercedes Landete, "Uncovering latent consensus in heterogeneous
   populations: The Mixture Linear Ordering Problem", arXiv:2605.14596,
   https://arxiv.org/abs/2605.14596. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14596.Formulations
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Geometric Interpretation and Linear Ordering Polytope for $\mathrm{MLOP}_g$

Formalization of Section 3.3 of *Uncovering latent consensus in heterogeneous populations: The
Mixture Linear Ordering Problem* (Aledo, Domínguez, Jaime-Alcántara, Landete, `arXiv:2605.14596`).

## Main declarations

- **Upper-triangular $\ell_1$ space**: `UpperPair`, `card_upperPair`, `UpperL1Space`,
  `finrank_upperL1Space`, `upperL1Space_norm_eq`, `upperL1Space_dist_eq`, `prefUpperVec`,
  `permIncidence`, `permIncidence_injective`.
- **Linear ordering polytope and $g$-group mixtures**: `linearOrderingVertices`,
  `linearOrderingVertices_eq_upperLOPBinaryOrder`, `linearOrderingPolytope`,
  `isCompact_linearOrderingPolytope`, `extremePoints_linearOrderingPolytope_eq`,
  `affineSpan_linearOrderingPolytope_eq_top`, `interior_linearOrderingPolytope_nonempty`,
  `restrictedLinearOrderingPolytope`,
  `restrictedLinearOrderingPolytope_subset_linearOrderingPolytope`,
  `isCompact_restrictedLinearOrderingPolytope`, `restrictedLinearOrderingPolytope_mono`.
- **Geometric $\ell_1$ reformulation and Carathéodory bounds**: `upperMixtureL1Obj`,
  `upperMixtureL1Opt`, `upperMixtureL1Opt_eq_sInf_restrictedLinearOrderingPolytope`,
  `exists_mem_restrictedLinearOrderingPolytope_norm_sub_eq`,
  `restrictedLinearOrderingPolytope_eq_of_choose_add_one_le`,
  `upperMixtureL1Opt_eq_sInf_linearOrderingPolytope_of_choose_add_one_le`,
  `upperMixtureL1Opt_eq_sInf_linearOrderingPolytope_of_notMem_interior`,
  `mlopL1OptVal_eq_sInf_restrictedLinearOrderingPolytope`,
  `mlopL1OptVal_eq_sInf_linearOrderingPolytope_of_choose_add_one_le`,
  `mlopOptVal_eq_of_choose_add_one_le`,
  `mlopL1OptVal_eq_sInf_linearOrderingPolytope_of_notMem_interior`,
  `mlopOptVal_eq_of_notMem_interior`.
- **Three-item geometry and concrete examples**: see `Papers.arxiv_2605_14596.PolytopeExamples`.

## Source correspondence

- `\label{subsec:geo}`: `UpperPair`, `UpperL1Space`, `linearOrderingVertices` ($\mathcal{L}$),
  `linearOrderingPolytope` ($\mathcal{P}$), `affineSpan_linearOrderingPolytope_eq_top`,
  `restrictedLinearOrderingPolytope` ($\mathcal{P}_g$).
- `\eqref{model:MLOP_L1}` and `\label{prop:geometry_Pg}`: `upperMixtureL1Obj`, `upperMixtureL1Opt`,
  `upperMixtureL1Opt_eq_sInf_restrictedLinearOrderingPolytope`,
  `exists_mem_restrictedLinearOrderingPolytope_norm_sub_eq`,
  `mlopL1OptVal_eq_sInf_restrictedLinearOrderingPolytope`.
- `\label{cor:geometry_full}`: `restrictedLinearOrderingPolytope_eq_of_choose_add_one_le`,
  `upperMixtureL1Opt_eq_sInf_linearOrderingPolytope_of_choose_add_one_le`,
  `mlopL1OptVal_eq_sInf_linearOrderingPolytope_of_choose_add_one_le`,
  `mlopOptVal_eq_of_choose_add_one_le`.
- `\label{cor:geometry_outside}`:
  `exists_mem_restrictedLinearOrderingPolytope_norm_sub_eq_of_notMem_interior`,
  `upperMixtureL1Opt_eq_sInf_linearOrderingPolytope_of_notMem_interior`,
  `mlopL1OptVal_eq_sInf_linearOrderingPolytope_of_notMem_interior`,
  `mlopOptVal_eq_of_notMem_interior`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_14596

open Finset

/-! ### Upper-triangular pairs and $\ell_1$ space -/

section UpperL1Space

/-- Strictly upper-triangular pairs `(r, s)` with `r < s` in `Fin n`. -/
abbrev UpperPair (n : ℕ) : Type :=
  {p : Fin n × Fin n // p.1 < p.2}

/-- There are `n.choose 2` strictly upper-triangular pairs in `Fin n × Fin n`. -/
theorem card_upperPair (n : ℕ) : Fintype.card (UpperPair n) = n.choose 2 := by
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  simp_rw [← Finset.card_filter]
  exact sum_card_filter_lt_eq_choose_two n

lemma sum_upperPair_eq_double_sum {n : ℕ} (f : Fin n → Fin n → ℝ) :
    (∑ e : UpperPair n, f e.1.1 e.1.2) =
      ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s ↦ r < s), f r s := by
  have h1 : (∑ e : UpperPair n, f e.1.1 e.1.2) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), f p.1 p.2 := by
    rw [← Finset.sum_subtype (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2))
      (fun _ ↦ by simp) (fun p ↦ f p.1 p.2)]
  rw [h1, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_filter]

/-- The $\binom{n}{2}$-dimensional real vector space on strictly upper-triangular pairs equipped
with the $\ell_1$ norm. -/
abbrev UpperL1Space (n : ℕ) : Type :=
  PiLp 1 (fun _ : UpperPair n ↦ ℝ)

/-- The vector space `UpperL1Space n` has dimension `n.choose 2` over `ℝ`. -/
theorem finrank_upperL1Space (n : ℕ) : Module.finrank ℝ (UpperL1Space n) = n.choose 2 := by
  rw [(WithLp.linearEquiv 1 ℝ (UpperPair n → ℝ)).finrank_eq, Module.finrank_pi, card_upperPair]

@[simp]
lemma upperL1Space_norm_eq (n : ℕ) (p : UpperL1Space n) :
    ‖p‖ = ∑ e : UpperPair n, |p e| := by
  simpa [Real.norm_eq_abs] using PiLp.norm_eq_of_L1 p

lemma upperL1Space_norm_sub_eq (n : ℕ) (p c : UpperL1Space n) :
    ‖p - c‖ = ∑ e : UpperPair n, |p e - c e| := by
  simp

/-- The metric distance in `UpperL1Space n` equals the sum of coordinatewise absolute
differences. -/
lemma upperL1Space_dist_eq (n : ℕ) (p c : UpperL1Space n) :
    dist p c = ∑ e : UpperPair n, |p e - c e| := by
  simpa [Real.dist_eq] using PiLp.dist_eq_of_L1 p c

/-- The vector of strictly upper-triangular entries of a preference matrix `C`. -/
noncomputable def prefUpperVec {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) : UpperL1Space n :=
  WithLp.toLp 1 fun e : UpperPair n ↦ C e.1.1 e.1.2

/-- Definitional unfolding of `prefUpperVec`. -/
theorem prefUpperVec_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    prefUpperVec C = WithLp.toLp 1 fun e : UpperPair n ↦ C e.1.1 e.1.2 := rfl

/-- Coordinatewise evaluation of `prefUpperVec`. -/
@[simp, grind =]
lemma prefUpperVec_apply {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (e : UpperPair n) :
    prefUpperVec C e = C e.1.1 e.1.2 := rfl

/-- Strictly upper-triangular `{0, 1}` incidence vector of a permutation `σ`. -/
noncomputable def permIncidence {n : ℕ} (σ : Equiv.Perm (Fin n)) : UpperL1Space n :=
  WithLp.toLp 1 fun e : UpperPair n ↦ permPrecedence σ e.1.1 e.1.2

/-- Definitional unfolding of `permIncidence`. -/
theorem permIncidence_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permIncidence σ = WithLp.toLp 1 fun e : UpperPair n ↦ permPrecedence σ e.1.1 e.1.2 := rfl

/-- Coordinatewise evaluation of `permIncidence`. -/
@[simp, grind =]
lemma permIncidence_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : UpperPair n) :
    permIncidence σ e = permPrecedence σ e.1.1 e.1.2 := rfl

lemma permIncidence_zero_or_one {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : UpperPair n) :
    permIncidence σ e = 0 ∨ permIncidence σ e = 1 := by
  rw [permIncidence_apply]
  exact permPrecedence_eq_zero_or_one σ e.1.1 e.1.2

lemma permIncidence_nonneg {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : UpperPair n) :
    0 ≤ permIncidence σ e := by
  rcases permIncidence_zero_or_one σ e with h0 | h1 <;> linarith

lemma permIncidence_le_one {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : UpperPair n) :
    permIncidence σ e ≤ 1 := by
  rcases permIncidence_zero_or_one σ e with h0 | h1 <;> linarith

/-- Distinct permutations have distinct strictly upper-triangular incidence vectors. -/
theorem permIncidence_injective (n : ℕ) :
    Function.Injective (permIncidence (n := n)) := by
  intro σ₁ σ₂ h
  obtain ⟨_, _, huniq⟩ := (isUpperLOPBinaryOrder_permPrecedence σ₁).existsUnique_perm
  have h1 : ∀ r s : Fin n, r < s → permPrecedence σ₁ r s = permPrecedence σ₁ r s :=
    fun _ _ _ ↦ rfl
  have h2 : ∀ r s : Fin n, r < s → permPrecedence σ₁ r s = permPrecedence σ₂ r s := by
    intro r s hrs
    have he := congrArg (fun v : UpperL1Space n ↦ v ⟨(r, s), hrs⟩) h
    simpa [permIncidence_apply] using he
  exact (huniq σ₁ h1).trans (huniq σ₂ h2).symm

end UpperL1Space

/-! ### Linear ordering polytope $\mathcal{P}$ and restricted mixture sets $\mathcal{P}_g$ -/

section Polytope

/-- The set $\mathcal{L}$ of strictly upper-triangular incidence vectors of all linear orders
on `Fin n`. -/
noncomputable def linearOrderingVertices (n : ℕ) : Set (UpperL1Space n) :=
  Set.range (permIncidence (n := n))

/-- Definitional unfolding of `linearOrderingVertices`. -/
theorem linearOrderingVertices_def (n : ℕ) :
    linearOrderingVertices n = Set.range (permIncidence (n := n)) := rfl

lemma mem_linearOrderingVertices_iff {n : ℕ} (p : UpperL1Space n) :
    p ∈ linearOrderingVertices n ↔ ∃ σ : Equiv.Perm (Fin n), permIncidence σ = p :=
  Iff.rfl

/-- Characterization of `linearOrderingVertices n` as vectors satisfying `IsUpperLOPBinaryOrder`. -/
theorem linearOrderingVertices_eq_upperLOPBinaryOrder (n : ℕ) :
    linearOrderingVertices n =
      {p : UpperL1Space n |
        IsUpperLOPBinaryOrder (fun r s ↦ if h : r < s then p ⟨(r, s), h⟩ else 0)} := by
  ext p
  rw [mem_linearOrderingVertices_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨σ, rfl⟩
    rw [isUpperLOPBinaryOrder_iff]
    have hperm := (isUpperLOPBinaryOrder_iff.mp (isUpperLOPBinaryOrder_permPrecedence σ))
    refine ⟨fun r s t hrs hst ↦ ?_, fun r s t hrs hst ↦ ?_, fun r s hrs ↦ ?_⟩
    · simpa [hrs, hst, hrs.trans hst, permIncidence_apply] using hperm.1 r s t hrs hst
    · simpa [hrs, hst, hrs.trans hst, permIncidence_apply] using hperm.2.1 r s t hrs hst
    · simpa [hrs, permIncidence_apply] using hperm.2.2 r s hrs
  · intro hp
    obtain ⟨σ, hσ, _⟩ := hp.existsUnique_perm
    refine ⟨σ, ?_⟩
    ext e
    rw [permIncidence_apply]
    have := hσ e.1.1 e.1.2 e.2
    simpa [e.2] using this.symm

lemma mem_linearOrderingVertices_iff_exists {n : ℕ} (p : UpperL1Space n) :
    p ∈ linearOrderingVertices n ↔
      ∃ x : Fin n → Fin n → ℝ,
        IsUpperLOPBinaryOrder x ∧
        p = WithLp.toLp 1 fun e : UpperPair n ↦ x e.1.1 e.1.2 := by
  rw [linearOrderingVertices_eq_upperLOPBinaryOrder]
  constructor
  · intro hp
    refine ⟨fun r s ↦ if h : r < s then p ⟨(r, s), h⟩ else 0, hp, ?_⟩
    ext e
    simp [e.2]
  · rintro ⟨x, hx, rfl⟩
    rw [Set.mem_ofPred_eq, isUpperLOPBinaryOrder_iff]
    rw [isUpperLOPBinaryOrder_iff] at hx
    refine ⟨fun r s t hrs hst ↦ ?_, fun r s t hrs hst ↦ ?_, fun r s hrs ↦ ?_⟩
    · simpa [hrs, hst, hrs.trans hst] using hx.1 r s t hrs hst
    · simpa [hrs, hst, hrs.trans hst] using hx.2.1 r s t hrs hst
    · simpa [hrs] using hx.2.2 r s hrs

/-- The vertex set $\mathcal{L}$ is finite. -/
theorem finite_linearOrderingVertices (n : ℕ) : (linearOrderingVertices n).Finite :=
  Set.finite_range _

/-- The vertex set $\mathcal{L}$ is nonempty. -/
theorem nonempty_linearOrderingVertices (n : ℕ) : (linearOrderingVertices n).Nonempty :=
  ⟨permIncidence (Equiv.refl (Fin n)), Equiv.refl (Fin n), rfl⟩

/-- The projected linear ordering polytope $\mathcal{P} := \mathrm{conv}(\mathcal{L})$ in
`UpperL1Space n`. -/
noncomputable def linearOrderingPolytope (n : ℕ) : Set (UpperL1Space n) :=
  convexHull ℝ (linearOrderingVertices n)

/-- Definitional unfolding of `linearOrderingPolytope`. -/
theorem linearOrderingPolytope_def (n : ℕ) :
    linearOrderingPolytope n = convexHull ℝ (linearOrderingVertices n) := rfl

/-- The linear ordering polytope $\mathcal{P}$ is convex. -/
theorem convex_linearOrderingPolytope (n : ℕ) : Convex ℝ (linearOrderingPolytope n) :=
  convex_convexHull ℝ _

/-- Every linear ordering vertex belongs to the linear ordering polytope $\mathcal{P}$. -/
theorem subset_linearOrderingPolytope (n : ℕ) :
    linearOrderingVertices n ⊆ linearOrderingPolytope n :=
  subset_convexHull ℝ _

/-- The linear ordering polytope $\mathcal{P}$ is compact. -/
theorem isCompact_linearOrderingPolytope (n : ℕ) : IsCompact (linearOrderingPolytope n) :=
  (finite_linearOrderingVertices n).isCompact_convexHull ℝ

/-- The linear ordering polytope $\mathcal{P}$ is closed. -/
theorem isClosed_linearOrderingPolytope (n : ℕ) : IsClosed (linearOrderingPolytope n) :=
  (isCompact_linearOrderingPolytope n).isClosed

/-- The linear ordering polytope $\mathcal{P}$ is nonempty for every `n : ℕ`. -/
theorem nonempty_linearOrderingPolytope (n : ℕ) : (linearOrderingPolytope n).Nonempty :=
  (nonempty_linearOrderingVertices n).mono (subset_linearOrderingPolytope n)

lemma mem_linearOrderingPolytope_zero_le_one {n : ℕ} {p : UpperL1Space n}
    (hp : p ∈ linearOrderingPolytope n) (e : UpperPair n) : 0 ≤ p e ∧ p e ≤ 1 := by
  let cube : Set (UpperL1Space n) := {q | ∀ e : UpperPair n, 0 ≤ q e ∧ q e ≤ 1}
  have hconv : Convex ℝ cube := by
    intro x hx y hy a b ha hb hab e
    simp only [cube, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    constructor
    · exact add_nonneg (mul_nonneg ha (hx e).1) (mul_nonneg hb (hy e).1)
    · calc
        a * x e + b * y e ≤ a * 1 + b * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left (hx e).2 ha)
            (mul_le_mul_of_nonneg_left (hy e).2 hb)
        _ = 1 := by linarith
  have hsub : linearOrderingVertices n ⊆ cube := by
    rintro _ ⟨σ, rfl⟩ e'
    exact ⟨permIncidence_nonneg σ e', permIncidence_le_one σ e'⟩
  exact convexHull_min hsub hconv hp e

/-- The extreme points of the projected linear ordering polytope $\mathcal{P}$ coincide with its
generating vertex set $\mathcal{L}$. -/
theorem extremePoints_linearOrderingPolytope_eq (n : ℕ) :
    (linearOrderingPolytope n).extremePoints ℝ = linearOrderingVertices n := by
  refine subset_antisymm extremePoints_convexHull_subset ?_
  rintro p ⟨σ, rfl⟩
  rw [mem_extremePoints_iff_left]
  refine ⟨subset_linearOrderingPolytope n ⟨σ, rfl⟩, fun x hx y hy hseg ↦ ?_⟩
  obtain ⟨a, b, ha, hb, hab, hmix⟩ := hseg
  have hcoord : ∀ e : UpperPair n, x e = permIncidence σ e ∧ y e = permIncidence σ e := by
    intro e
    have hxeq := congrArg (fun v : UpperL1Space n ↦ v e) hmix
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hxeq
    have hx01 := mem_linearOrderingPolytope_zero_le_one hx e
    have hy01 := mem_linearOrderingPolytope_zero_le_one hy e
    rcases permIncidence_zero_or_one σ e with h0 | h1
    · rw [h0] at hxeq ⊢
      have ha0 : a * x e = 0 := by nlinarith
      have hb0 : b * y e = 0 := by nlinarith
      exact ⟨(mul_eq_zero.mp ha0).resolve_left ha.ne',
        (mul_eq_zero.mp hb0).resolve_left hb.ne'⟩
    · rw [h1] at hxeq ⊢
      have ha1 : a * (1 - x e) = 0 := by nlinarith
      have hb1 : b * (1 - y e) = 0 := by nlinarith
      exact ⟨by linarith [(mul_eq_zero.mp ha1).resolve_left ha.ne'],
        by linarith [(mul_eq_zero.mp hb1).resolve_left hb.ne']⟩
  exact PiLp.ext fun e ↦ (hcoord e).1

private lemma isUpperLOPBinaryOrder_of_score {n : ℕ} (sc : Fin n → ℕ) :
    IsUpperLOPBinaryOrder (fun a b ↦ if sc a < sc b then (1 : ℝ) else 0) := by
  rw [isUpperLOPBinaryOrder_iff]
  refine ⟨fun r s t _ _ ↦ ?_, fun r s t _ _ ↦ ?_, fun r s _ ↦ ?_⟩
  · by_cases hrs : sc r < sc s <;> by_cases hst : sc s < sc t <;> by_cases hrt : sc r < sc t
    · simp [hrs, hst, hrt]
    · exact absurd (hrs.trans hst) hrt
    all_goals simp [hrs, hst, hrt]
  · by_cases hrs : sc r < sc s <;> by_cases hst : sc s < sc t <;> by_cases hrt : sc r < sc t
    · simp [hrs, hst, hrt]
    · simp [hrs, hst, hrt]
    · simp [hrs, hst, hrt]
    · simp [hrs, hst, hrt]
    · simp [hrs, hst, hrt]
    · simp [hrs, hst, hrt]
    · exact absurd (lt_of_le_of_lt (le_of_not_gt hrs) (lt_of_lt_of_le hrt (le_of_not_gt hst)))
        (lt_irrefl _)
    · simp [hrs, hst, hrt]
  · split_ifs <;> simp

/-- The vertex set $\mathcal{L}$ spans `UpperL1Space n` as a vector difference space. -/
theorem vectorSpan_linearOrderingVertices_eq_top (n : ℕ) :
    vectorSpan ℝ (linearOrderingVertices n) = ⊤ := by
  classical
  refine eq_top_iff.mpr ?_
  have hbasis := (PiLp.basisFun 1 ℝ (UpperPair n)).span_eq
  rw [← hbasis, Submodule.span_le]
  rintro _ ⟨e, rfl⟩
  rw [PiLp.basisFun_apply]
  let r := e.1.1
  let s := e.1.2
  have hrs : r < s := e.2
  let sc₁ : Fin n → ℕ := fun u ↦ if u = r then 0 else if u = s then 1 else u.val + 2
  let sc₂ : Fin n → ℕ := fun u ↦ if u = r then 1 else if u = s then 0 else u.val + 2
  let v₁ : UpperL1Space n :=
    WithLp.toLp 1 fun e' : UpperPair n ↦ if sc₁ e'.1.1 < sc₁ e'.1.2 then 1 else 0
  let v₂ : UpperL1Space n :=
    WithLp.toLp 1 fun e' : UpperPair n ↦ if sc₂ e'.1.1 < sc₂ e'.1.2 then 1 else 0
  have hv₁ : v₁ ∈ linearOrderingVertices n :=
    (mem_linearOrderingVertices_iff_exists v₁).mpr ⟨_, isUpperLOPBinaryOrder_of_score sc₁, rfl⟩
  have hv₂ : v₂ ∈ linearOrderingVertices n :=
    (mem_linearOrderingVertices_iff_exists v₂).mpr ⟨_, isUpperLOPBinaryOrder_of_score sc₂, rfl⟩
  have hdiff : v₁ - v₂ = PiLp.single 1 e (1 : ℝ) := by
    ext e'
    simp only [v₁, v₂, PiLp.sub_apply, PiLp.single_apply]
    by_cases he : e' = e
    · subst he
      simp [sc₁, sc₂, r, s, hrs.ne.symm]
    · have hlt' : e'.1.1.val < e'.1.2.val := e'.2
      have hlt : r.val < s.val := hrs
      have hne_pair : ¬ (e'.1.1 = r ∧ e'.1.2 = s) := by
        rintro ⟨h1, h2⟩
        exact he (Subtype.ext (Prod.ext h1 h2))
      have hiff : sc₁ e'.1.1 < sc₁ e'.1.2 ↔ sc₂ e'.1.1 < sc₂ e'.1.2 := by
        dsimp only [sc₁, sc₂]
        split_ifs <;> simp_all [Fin.ext_iff]
        omega
      by_cases h1 : sc₁ e'.1.1 < sc₁ e'.1.2
      · by_cases h2 : sc₂ e'.1.1 < sc₂ e'.1.2
        · simp [he, h1, h2]
        · exact absurd (hiff.mp h1) h2
      · by_cases h2 : sc₂ e'.1.1 < sc₂ e'.1.2
        · exact absurd (hiff.mpr h2) h1
        · simp [he, h1, h2]
  change PiLp.single 1 e (1 : ℝ) ∈ vectorSpan ℝ (linearOrderingVertices n)
  rw [← hdiff]
  exact vsub_mem_vectorSpan ℝ hv₁ hv₂

/-- The projected linear ordering polytope $\mathcal{P}$ is full-dimensional in `UpperL1Space n`. -/
theorem affineSpan_linearOrderingPolytope_eq_top (n : ℕ) :
    affineSpan ℝ (linearOrderingPolytope n) = ⊤ := by
  rw [linearOrderingPolytope_def, affineSpan_convexHull]
  exact (AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ (UpperL1Space n)
    (UpperL1Space n) (nonempty_linearOrderingVertices n)).mpr
    (vectorSpan_linearOrderingVertices_eq_top n)

/-- The projected linear ordering polytope $\mathcal{P}$ has nonempty interior for every `n`. -/
theorem interior_linearOrderingPolytope_nonempty (n : ℕ) :
    (interior (linearOrderingPolytope n)).Nonempty :=
  (convex_linearOrderingPolytope n).interior_nonempty_iff_affineSpan_eq_top.mpr
    (affineSpan_linearOrderingPolytope_eq_top n)

/-- The restricted set $\mathcal{P}_g$ of points expressible as a convex combination of at most
`g` linear ordering incidence vectors. -/
def restrictedLinearOrderingPolytope (n g : ℕ) : Set (UpperL1Space n) :=
  {p : UpperL1Space n |
    ∃ (x : Fin g → UpperL1Space n) (ω : Fin g → ℝ),
      (∀ i : Fin g, x i ∈ linearOrderingVertices n) ∧
      IsSimplexWeight ω ∧
      p = ∑ i : Fin g, ω i • x i}

/-- Definitional unfolding of `restrictedLinearOrderingPolytope`. -/
theorem restrictedLinearOrderingPolytope_def (n g : ℕ) :
    restrictedLinearOrderingPolytope n g =
      {p : UpperL1Space n |
        ∃ (x : Fin g → UpperL1Space n) (ω : Fin g → ℝ),
          (∀ i : Fin g, x i ∈ linearOrderingVertices n) ∧
          IsSimplexWeight ω ∧
          p = ∑ i : Fin g, ω i • x i} := rfl

lemma mem_restrictedLinearOrderingPolytope_iff {n g : ℕ} {p : UpperL1Space n} :
    p ∈ restrictedLinearOrderingPolytope n g ↔
      ∃ (x : Fin g → UpperL1Space n) (ω : Fin g → ℝ),
        (∀ i : Fin g, x i ∈ linearOrderingVertices n) ∧
        IsSimplexWeight ω ∧
        p = ∑ i : Fin g, ω i • x i := Iff.rfl

/-- Every point of $\mathcal{P}_g$ belongs to the linear ordering polytope $\mathcal{P}$. -/
theorem restrictedLinearOrderingPolytope_subset_linearOrderingPolytope (n g : ℕ) :
    restrictedLinearOrderingPolytope n g ⊆ linearOrderingPolytope n := by
  rintro p ⟨x, ω, hx, hω, rfl⟩
  rw [linearOrderingPolytope_def]
  exact (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hω.nonneg i) hω.sum_eq_one
    fun i _ ↦ subset_convexHull ℝ _ (hx i)

/-- The restricted mixture set $\mathcal{P}_g$ is compact. -/
theorem isCompact_restrictedLinearOrderingPolytope (n g : ℕ) :
    IsCompact (restrictedLinearOrderingPolytope n g) := by
  let K : Set ((Fin g → ℝ) × (Fin g → UpperL1Space n)) :=
    (Set.univ.pi (fun _ ↦ Set.Icc 0 1) ×ˢ Set.univ.pi (fun _ ↦ linearOrderingVertices n)) ∩
      {q | ∑ i : Fin g, q.1 i = 1}
  have hV : IsCompact (linearOrderingVertices n) :=
    (finite_linearOrderingVertices n).isCompact
  have hK : IsCompact K :=
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_univ_pi fun _ ↦ hV)).inter_right
      (isClosed_eq (by fun_prop) continuous_const)
  have himg : restrictedLinearOrderingPolytope n g =
      (fun q : (Fin g → ℝ) × (Fin g → UpperL1Space n) ↦ ∑ i : Fin g, q.1 i • q.2 i) '' K := by
    ext p
    rw [mem_restrictedLinearOrderingPolytope_iff]
    constructor
    · rintro ⟨x, ω, hx, hω, rfl⟩
      exact ⟨(ω, x), ⟨⟨fun i _ ↦ ⟨hω.nonneg i, hω.le_one i⟩, fun i _ ↦ hx i⟩, hω.sum_eq_one⟩,
        rfl⟩
    · rintro ⟨⟨ω, x⟩, ⟨⟨hω01, hx⟩, hωsum⟩, rfl⟩
      exact ⟨x, ω, fun i ↦ hx i (Set.mem_univ i),
        ⟨fun i ↦ (hω01 i (Set.mem_univ i)).1, hωsum⟩, rfl⟩
  rw [himg]
  exact hK.image (by fun_prop)

/-- The restricted mixture set $\mathcal{P}_g$ is closed. -/
theorem isClosed_restrictedLinearOrderingPolytope (n g : ℕ) :
    IsClosed (restrictedLinearOrderingPolytope n g) :=
  (isCompact_restrictedLinearOrderingPolytope n g).isClosed

/-- For `1 ≤ g`, the restricted mixture set $\mathcal{P}_g$ is nonempty. -/
theorem nonempty_restrictedLinearOrderingPolytope {n g : ℕ} (hg : 1 ≤ g) :
    (restrictedLinearOrderingPolytope n g).Nonempty := by
  have hgpos : 0 < g := by omega
  let i0 : Fin g := ⟨0, hgpos⟩
  let x : Fin g → UpperL1Space n := fun _ ↦ permIncidence (Equiv.refl (Fin n))
  let ω : Fin g → ℝ := fun i ↦ if i = i0 then 1 else 0
  refine ⟨∑ i : Fin g, ω i • x i, x, ω, fun _ ↦ ⟨Equiv.refl (Fin n), rfl⟩, ⟨fun i ↦ ?_, ?_⟩,
    rfl⟩
  · dsimp only [ω]; split_ifs <;> norm_num
  · dsimp only [ω]; simp [Finset.sum_ite_eq']

/-- Enlarging the number of mixture groups preserves membership in $\mathcal{P}_g$. -/
theorem restrictedLinearOrderingPolytope_le_succ (n g : ℕ) :
    restrictedLinearOrderingPolytope n g ⊆ restrictedLinearOrderingPolytope n (g + 1) := by
  rintro p ⟨x, ω, hx, hω, rfl⟩
  refine ⟨Fin.snoc x (permIncidence (Equiv.refl (Fin n))), Fin.snoc ω 0, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa using ⟨Equiv.refl (Fin n), rfl⟩
    · simpa using hx j
  · intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp
    · simpa using hω.nonneg j
  · rw [Fin.sum_univ_castSucc]
    simp [hω.sum_eq_one]
  · rw [Fin.sum_univ_castSucc]
    simp

/-- Monotonicity of $\mathcal{P}_g$ for `g₁ ≤ g₂`. -/
theorem restrictedLinearOrderingPolytope_mono {n g₁ g₂ : ℕ} (hg : g₁ ≤ g₂) :
    restrictedLinearOrderingPolytope n g₁ ⊆ restrictedLinearOrderingPolytope n g₂ := by
  induction hg with
  | refl => exact Set.Subset.rfl
  | @step m _ ih => exact ih.trans (restrictedLinearOrderingPolytope_le_succ n m)

lemma restrictedLinearOrderingPolytope_one_eq (n : ℕ) :
    restrictedLinearOrderingPolytope n 1 = linearOrderingVertices n := by
  ext p
  rw [mem_restrictedLinearOrderingPolytope_iff]
  constructor
  · rintro ⟨x, ω, hx, hω, rfl⟩
    have hw0 : ω 0 = 1 := by simpa using hω.sum_eq_one
    simpa [hw0] using hx 0
  · intro hp
    exact ⟨fun _ ↦ p, fun _ ↦ 1, fun _ ↦ hp, ⟨fun _ ↦ zero_le_one, by simp⟩, by simp⟩

end Polytope

/-! ### Upper-triangular $\ell_1$ objective and geometric reformulation -/

section UpperL1Objective

/-- Upper-triangular $\ell_1$ objective of a `g`-group mixture `(x, ω)` with respect to
preference matrix `C`. -/
def upperMixtureL1Obj {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin g → Fin n → Fin n → ℝ) (ω : Fin g → ℝ) : ℝ :=
  ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s ↦ r < s), |C r s - ∑ i : Fin g, ω i * x i r s|

/-- Definitional unfolding of `upperMixtureL1Obj`. -/
theorem upperMixtureL1Obj_def {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin g → Fin n → Fin n → ℝ) (ω : Fin g → ℝ) :
    upperMixtureL1Obj C x ω =
      ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s ↦ r < s),
        |C r s - ∑ i : Fin g, ω i * x i r s| := rfl

/-- Optimal objective value of the upper-triangular $\ell_1$ mixture problem with `g` groups. -/
noncomputable def upperMixtureL1Opt {n : ℕ} (g : ℕ) (C : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sInf {val : ℝ | ∃ (x : Fin g → Fin n → Fin n → ℝ) (ω : Fin g → ℝ),
    (∀ i : Fin g, IsUpperLOPBinaryOrder (x i)) ∧
    IsSimplexWeight ω ∧
    val = upperMixtureL1Obj C x ω}

/-- Definitional unfolding of `upperMixtureL1Opt`. -/
theorem upperMixtureL1Opt_def {n : ℕ} (g : ℕ) (C : Matrix (Fin n) (Fin n) ℝ) :
    upperMixtureL1Opt g C =
      sInf {val : ℝ | ∃ (x : Fin g → Fin n → Fin n → ℝ) (ω : Fin g → ℝ),
        (∀ i : Fin g, IsUpperLOPBinaryOrder (x i)) ∧
        IsSimplexWeight ω ∧
        val = upperMixtureL1Obj C x ω} := rfl

/-- Exact equality between the $\ell_1$ objective of `(x, ω)` and the `UpperL1Space n` norm
distance to `prefUpperVec C`. -/
theorem upperMixtureL1Obj_eq_norm_sub {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin g → Fin n → Fin n → ℝ) (ω : Fin g → ℝ) :
    upperMixtureL1Obj C x ω =
      ‖(∑ i : Fin g, ω i • WithLp.toLp 1 (fun e : UpperPair n ↦ x i e.1.1 e.1.2)) -
        prefUpperVec C‖ := by
  rw [upperMixtureL1Obj_def, upperL1Space_norm_sub_eq]
  have hrhs :
      (∑ e : UpperPair n,
        |(∑ i : Fin g, ω i • WithLp.toLp 1 (fun e' : UpperPair n ↦ x i e'.1.1 e'.1.2)) e -
          prefUpperVec C e|) =
      ∑ e : UpperPair n, |C e.1.1 e.1.2 - ∑ i : Fin g, ω i * x i e.1.1 e.1.2| := by
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have heval : ∀ (f : Fin g → UpperL1Space n),
        (∑ i : Fin g, f i) e = ∑ i : Fin g, f i e := fun f ↦ by
      induction (Finset.univ : Finset (Fin g)) using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
    rw [heval]
    have hsum :
        (∑ i : Fin g, (ω i • WithLp.toLp 1 (fun e' : UpperPair n ↦ x i e'.1.1 e'.1.2)) e) =
          ∑ i : Fin g, ω i * x i e.1.1 e.1.2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [PiLp.smul_apply, smul_eq_mul]
    rw [hsum, prefUpperVec_apply]
    exact abs_sub_comm _ _
  rw [hrhs, sum_upperPair_eq_double_sum (fun r s ↦ |C r s - ∑ i : Fin g, ω i * x i r s|)]

private lemma image_norm_restricted_eq_obj_set {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    {val : ℝ | ∃ (x : Fin g → Fin n → Fin n → ℝ) (ω : Fin g → ℝ),
      (∀ i : Fin g, IsUpperLOPBinaryOrder (x i)) ∧
      IsSimplexWeight ω ∧
      val = upperMixtureL1Obj C x ω} =
    (fun p : UpperL1Space n ↦ ‖p - prefUpperVec C‖) '' restrictedLinearOrderingPolytope n g := by
  ext val
  constructor
  · rintro ⟨x, ω, hx, hω, rfl⟩
    let v : Fin g → UpperL1Space n :=
      fun i ↦ WithLp.toLp 1 fun e : UpperPair n ↦ x i e.1.1 e.1.2
    refine ⟨∑ i : Fin g, ω i • v i, ⟨v, ω, fun i ↦ ?_, hω, rfl⟩, ?_⟩
    · exact (mem_linearOrderingVertices_iff_exists (v i)).mpr ⟨x i, hx i, rfl⟩
    · exact (upperMixtureL1Obj_eq_norm_sub C x ω).symm
  · rintro ⟨p, ⟨v, ω, hv, hω, rfl⟩, rfl⟩
    have hx : ∀ i : Fin g, ∃ xi : Fin n → Fin n → ℝ,
        IsUpperLOPBinaryOrder xi ∧
        v i = WithLp.toLp 1 fun e : UpperPair n ↦ xi e.1.1 e.1.2 :=
      fun i ↦ (mem_linearOrderingVertices_iff_exists (v i)).mp (hv i)
    choose x hx_ord hv_eq using hx
    refine ⟨x, ω, hx_ord, hω, ?_⟩
    have hsum_eq :
        (∑ i : Fin g, ω i • WithLp.toLp 1 (fun e : UpperPair n ↦ x i e.1.1 e.1.2)) =
          ∑ i : Fin g, ω i • v i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← hv_eq i]
    rw [upperMixtureL1Obj_eq_norm_sub, hsum_eq]

/-- Attainment of the minimum distance in $\mathcal{P}_g$ for every `g ≥ 1`. -/
theorem exists_mem_restrictedLinearOrderingPolytope_norm_sub_eq {n g : ℕ} (hg : 1 ≤ g)
    (C : Matrix (Fin n) (Fin n) ℝ) :
    ∃ p ∈ restrictedLinearOrderingPolytope n g,
      IsLeast ((fun q : UpperL1Space n ↦ ‖q - prefUpperVec C‖) ''
        restrictedLinearOrderingPolytope n g) ‖p - prefUpperVec C‖ ∧
      upperMixtureL1Opt g C = ‖p - prefUpperVec C‖ := by
  have hcont : Continuous (fun q : UpperL1Space n ↦ ‖q - prefUpperVec C‖) :=
    continuous_norm.comp (continuous_id.sub continuous_const)
  obtain ⟨p, hp, hmin⟩ := (isCompact_restrictedLinearOrderingPolytope n g).exists_isMinOn
    (nonempty_restrictedLinearOrderingPolytope hg) hcont.continuousOn
  have hleast : IsLeast ((fun q : UpperL1Space n ↦ ‖q - prefUpperVec C‖) ''
      restrictedLinearOrderingPolytope n g) ‖p - prefUpperVec C‖ := by
    refine ⟨⟨p, hp, rfl⟩, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    exact hmin hq
  refine ⟨p, hp, hleast, ?_⟩
  rw [upperMixtureL1Opt_def, image_norm_restricted_eq_obj_set]
  exact hleast.csInf_eq

/-- For every `g ≥ 1`, minimizing the upper-triangular $\ell_1$ objective over `g` groups equals
minimizing the $\ell_1$ distance to `prefUpperVec C` over $\mathcal{P}_g$. -/
theorem upperMixtureL1Opt_eq_sInf_restrictedLinearOrderingPolytope {n g : ℕ} (hg : 1 ≤ g)
    (C : Matrix (Fin n) (Fin n) ℝ) :
    upperMixtureL1Opt g C =
      sInf ((fun p : UpperL1Space n ↦ ‖p - prefUpperVec C‖) ''
        restrictedLinearOrderingPolytope n g) := by
  obtain ⟨_, _, hleast, heq⟩ := exists_mem_restrictedLinearOrderingPolytope_norm_sub_eq hg C
  exact heq.trans hleast.csInf_eq.symm

/-- Any point `p ∈ restrictedLinearOrderingPolytope n g` (`g ≥ 1`) upper-bounds
`upperMixtureL1Opt g C` by `‖p - prefUpperVec C‖`. -/
theorem upperMixtureL1Opt_le_of_mem_restricted {n g : ℕ} (hg : 1 ≤ g)
    {C : Matrix (Fin n) (Fin n) ℝ} {p : UpperL1Space n}
    (hp : p ∈ restrictedLinearOrderingPolytope n g) :
    upperMixtureL1Opt g C ≤ ‖p - prefUpperVec C‖ := by
  obtain ⟨p₀, _, hleast, heq⟩ := exists_mem_restrictedLinearOrderingPolytope_norm_sub_eq hg C
  rw [heq]
  exact hleast.2 ⟨p, hp, rfl⟩

/-- Any uniform lower bound `b` on `‖p - prefUpperVec C‖` over $\mathcal{P}_g$ (`g ≥ 1`) is a lower
bound on `upperMixtureL1Opt g C`. -/
theorem le_upperMixtureL1Opt_of_forall_mem_restricted {n g : ℕ} (hg : 1 ≤ g)
    {C : Matrix (Fin n) (Fin n) ℝ} {b : ℝ}
    (hb : ∀ p ∈ restrictedLinearOrderingPolytope n g, b ≤ ‖p - prefUpperVec C‖) :
    b ≤ upperMixtureL1Opt g C := by
  obtain ⟨p₀, hp₀, _, heq⟩ := exists_mem_restrictedLinearOrderingPolytope_norm_sub_eq hg C
  rw [heq]
  exact hb p₀ hp₀

/-- Antitonicity of `upperMixtureL1Opt g C` in `g` for `1 ≤ g₁ ≤ g₂`. -/
theorem upperMixtureL1Opt_anti {n g₁ g₂ : ℕ} (hg₁ : 1 ≤ g₁) (hg : g₁ ≤ g₂)
    (C : Matrix (Fin n) (Fin n) ℝ) :
    upperMixtureL1Opt g₂ C ≤ upperMixtureL1Opt g₁ C := by
  obtain ⟨p, hp, _, heq⟩ := exists_mem_restrictedLinearOrderingPolytope_norm_sub_eq hg₁ C
  rw [heq]
  exact upperMixtureL1Opt_le_of_mem_restricted (hg₁.trans hg)
    (restrictedLinearOrderingPolytope_mono hg hp)

end UpperL1Objective

/-! ### Carathéodory bounds for $\mathcal{P}_g$ -/

section CaratheodoryBounds

private lemma mem_restrictedLinearOrderingPolytope_of_card_le {n g : ℕ} {ι : Type} [Fintype ι]
    {z : ι → UpperL1Space n} {w : ι → ℝ} {p : UpperL1Space n}
    (hzs : Set.range z ⊆ linearOrderingVertices n) (hw₀ : ∀ i : ι, 0 ≤ w i)
    (hw₁ : ∑ i : ι, w i = 1) (hp : ∑ i : ι, w i • z i = p)
    (hcard : Fintype.card ι ≤ g) :
    p ∈ restrictedLinearOrderingPolytope n g := by
  classical
  obtain ⟨i₀⟩ : Nonempty ι := by
    by_contra h
    simp [not_nonempty_iff.mp h] at hw₁
  have hcard' : Fintype.card ι ≤ Fintype.card (Fin g) := by simpa using hcard
  obtain ⟨φ⟩ := Function.Embedding.nonempty_of_card_le hcard'
  let x : Fin g → UpperL1Space n := Function.extend φ z (fun _ ↦ z i₀)
  let ω : Fin g → ℝ := Function.extend φ w 0
  refine ⟨x, ω, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro j
    by_cases hj : ∃ i : ι, φ i = j
    · obtain ⟨i, rfl⟩ := hj
      simpa [x, φ.injective.extend_apply] using hzs (Set.mem_range_self i)
    · simpa [x, Function.extend_apply' _ _ _ hj] using hzs (Set.mem_range_self i₀)
  · intro j
    by_cases hj : ∃ i : ι, φ i = j
    · obtain ⟨i, rfl⟩ := hj
      simpa [ω, φ.injective.extend_apply] using hw₀ i
    · simp [ω, Function.extend_apply' _ _ _ hj]
  · rw [← hw₁]
    exact (Fintype.sum_of_injective φ φ.injective w ω
      (fun j hj ↦ Function.extend_apply' w (0 : Fin g → ℝ) j hj)
      fun i ↦ (φ.injective.extend_apply w 0 i).symm).symm
  · rw [← hp]
    exact Fintype.sum_of_injective φ φ.injective (fun i ↦ w i • z i) (fun j ↦ ω j • x j)
      (fun j hj ↦ by simp [ω, Function.extend_apply' w (0 : Fin g → ℝ) j hj])
      fun i ↦ by simp [x, ω, φ.injective.extend_apply]

/-- By Carathéodory's theorem, $\mathcal{P}_g = \mathcal{P}$ whenever `g ≥ n.choose 2 + 1`. -/
theorem restrictedLinearOrderingPolytope_eq_of_choose_add_one_le {n g : ℕ}
    (hg : n.choose 2 + 1 ≤ g) :
    restrictedLinearOrderingPolytope n g = linearOrderingPolytope n := by
  refine subset_antisymm (restrictedLinearOrderingPolytope_subset_linearOrderingPolytope n g) ?_
  intro p hp
  rw [linearOrderingPolytope_def] at hp
  obtain ⟨ι, _, z, w, hzs, hz, hw₀, hw₁, rfl⟩ := eq_pos_convex_span_of_mem_convexHull hp
  have hcard : Fintype.card ι ≤ g := by
    calc
      Fintype.card ι ≤ Module.finrank ℝ (vectorSpan ℝ (Set.range z)) + 1 :=
        hz.card_le_finrank_succ
      _ ≤ Module.finrank ℝ (UpperL1Space n) + 1 :=
        Nat.add_le_add_right (Submodule.finrank_le _) 1
      _ = n.choose 2 + 1 := by rw [finrank_upperL1Space]
      _ ≤ g := hg
  exact mem_restrictedLinearOrderingPolytope_of_card_le hzs (fun i ↦ (hw₀ i).le) hw₁ rfl hcard

/-- Minimum $\ell_1$ distance to `prefUpperVec C` over $\mathcal{P}$ is always attained. -/
theorem exists_mem_linearOrderingPolytope_norm_sub_eq (n : ℕ) (C : Matrix (Fin n) (Fin n) ℝ) :
    ∃ p ∈ linearOrderingPolytope n,
      IsLeast ((fun q : UpperL1Space n ↦ ‖q - prefUpperVec C‖) '' linearOrderingPolytope n)
        ‖p - prefUpperVec C‖ := by
  have hcont : Continuous (fun q : UpperL1Space n ↦ ‖q - prefUpperVec C‖) :=
    continuous_norm.comp (continuous_id.sub continuous_const)
  obtain ⟨p, hp, hmin⟩ := (isCompact_linearOrderingPolytope n).exists_isMinOn
    (nonempty_linearOrderingPolytope n) hcont.continuousOn
  refine ⟨p, hp, ⟨p, hp, rfl⟩, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  exact hmin hq

/-- For `g ≥ n.choose 2 + 1`, the optimal $\ell_1$ mixture value over `g` groups equals the
minimum $\ell_1$ distance from `prefUpperVec C` to the full polytope $\mathcal{P}$. -/
theorem upperMixtureL1Opt_eq_sInf_linearOrderingPolytope_of_choose_add_one_le {n g : ℕ}
    (hg : n.choose 2 + 1 ≤ g) (C : Matrix (Fin n) (Fin n) ℝ) :
    upperMixtureL1Opt g C =
      sInf ((fun p : UpperL1Space n ↦ ‖p - prefUpperVec C‖) '' linearOrderingPolytope n) := by
  have hg1 : 1 ≤ g := by omega
  rw [upperMixtureL1Opt_eq_sInf_restrictedLinearOrderingPolytope hg1 C,
    restrictedLinearOrderingPolytope_eq_of_choose_add_one_le hg]

/-- For `g ≥ n.choose 2 + 1`, there exists a point in $\mathcal{P}$ attaining both the minimum
$\ell_1$ distance to `prefUpperVec C` over $\mathcal{P}$ and `upperMixtureL1Opt g C`. -/
theorem exists_mem_linearOrderingPolytope_norm_sub_eq_of_choose_add_one_le {n g : ℕ}
    (hg : n.choose 2 + 1 ≤ g) (C : Matrix (Fin n) (Fin n) ℝ) :
    ∃ p ∈ linearOrderingPolytope n,
      IsLeast ((fun q : UpperL1Space n ↦ ‖q - prefUpperVec C‖) '' linearOrderingPolytope n)
        ‖p - prefUpperVec C‖ ∧
      upperMixtureL1Opt g C = ‖p - prefUpperVec C‖ := by
  obtain ⟨p, hp, hleast⟩ := exists_mem_linearOrderingPolytope_norm_sub_eq n C
  exact ⟨p, hp, hleast,
    (upperMixtureL1Opt_eq_sInf_linearOrderingPolytope_of_choose_add_one_le hg C).trans
      hleast.csInf_eq⟩

/-- Any preference matrix whose upper-triangular vector lies outside
`interior (linearOrderingPolytope n)` must satisfy `2 ≤ n` (since for `n ≤ 1`,
`UpperL1Space n` is zero-dimensional and `interior (linearOrderingPolytope n) = Set.univ`). -/
theorem two_le_of_notMem_interior_linearOrderingPolytope {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ}
    (hc : prefUpperVec C ∉ interior (linearOrderingPolytope n)) : 2 ≤ n := by
  by_contra hn
  have hle : n ≤ 1 := by omega
  have hemp : IsEmpty (UpperPair n) := by
    refine ⟨fun e ↦ ?_⟩
    have h1 := e.2
    omega
  have hsub : Subsingleton (UpperL1Space n) :=
    ⟨fun x y ↦ PiLp.ext fun e ↦ False.elim (hemp.false e)⟩
  obtain ⟨p₀, hp₀⟩ := nonempty_linearOrderingPolytope n
  have huniv : linearOrderingPolytope n = Set.univ := by
    ext q
    simp only [Set.mem_univ, iff_true]
    rwa [Subsingleton.elim q p₀]
  apply hc
  rw [huniv, interior_univ]
  trivial

/-- If `prefUpperVec C ∉ interior (linearOrderingPolytope n)` and `g ≥ n.choose 2`, then the
$\ell_1$ projection of `prefUpperVec C` onto $\mathcal{P}$ lies in $\mathcal{P}_g$ and attains
`upperMixtureL1Opt g C`. -/
theorem exists_mem_restrictedLinearOrderingPolytope_norm_sub_eq_of_notMem_interior {n g : ℕ}
    (hg : n.choose 2 ≤ g) {C : Matrix (Fin n) (Fin n) ℝ}
    (hc : prefUpperVec C ∉ interior (linearOrderingPolytope n)) :
    ∃ p ∈ restrictedLinearOrderingPolytope n g,
      IsLeast ((fun q : UpperL1Space n ↦ ‖q - prefUpperVec C‖) '' linearOrderingPolytope n)
        ‖p - prefUpperVec C‖ ∧
      upperMixtureL1Opt g C = ‖p - prefUpperVec C‖ := by
  have hn2 : 2 ≤ n := two_le_of_notMem_interior_linearOrderingPolytope hc
  have hchoose_pos : 1 ≤ n.choose 2 := by
    have hn1 : 1 ≤ n - 1 := by omega
    have hmul : 2 ≤ n * (n - 1) := by nlinarith
    rw [Nat.choose_two_right]
    omega
  have hg1 : 1 ≤ g := hchoose_pos.trans hg
  obtain ⟨pStar, hpStar, hleast⟩ := exists_mem_linearOrderingPolytope_norm_sub_eq n C
  have hpStar_not_int : pStar ∉ interior (linearOrderingPolytope n) := by
    intro hpStar_int
    by_cases heq : pStar = prefUpperVec C
    · exact hc (heq ▸ hpStar_int)
    · have hnhds : (fun t : ℝ ↦ AffineMap.lineMap pStar (prefUpperVec C) t) ⁻¹'
          interior (linearOrderingPolytope n) ∈ nhds (0 : ℝ) := by
        refine (isOpen_interior.preimage AffineMap.lineMap_continuous).mem_nhds ?_
        simpa using hpStar_int
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
      let t : ℝ := min (δ / 2) (1 / 2)
      have ht_pos : 0 < t := lt_min (half_pos hδ) (by norm_num)
      have ht_lt_one : t < 1 := (min_le_right _ _).trans_lt (by norm_num)
      have ht_ball : t ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self hδ)
      have hqt : AffineMap.lineMap pStar (prefUpperVec C) t ∈ linearOrderingPolytope n :=
        interior_subset (hball ht_ball)
      have hnorm_lt :
          ‖AffineMap.lineMap pStar (prefUpperVec C) t - prefUpperVec C‖ <
            ‖pStar - prefUpperVec C‖ := by
        have hdiff : AffineMap.lineMap pStar (prefUpperVec C) t - prefUpperVec C =
            (1 - t) • (pStar - prefUpperVec C) := by
          rw [AffineMap.lineMap_apply_module]
          module
        rw [hdiff, norm_smul, Real.norm_of_nonneg (by linarith)]
        have hpos_norm : 0 < ‖pStar - prefUpperVec C‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
        nlinarith
      exact hnorm_lt.not_ge (hleast.2 ⟨_, hqt, rfl⟩)
  obtain ⟨ℓ, hℓ⟩ := geometric_hahn_banach_open_point
    (convex_linearOrderingPolytope n).interior isOpen_interior hpStar_not_int
  obtain ⟨y₀, hy₀⟩ := interior_linearOrderingPolytope_nonempty n
  have hℓ_y₀ : ℓ y₀ < ℓ pStar := hℓ y₀ hy₀
  have hℓ_le : ∀ y ∈ linearOrderingPolytope n, ℓ y ≤ ℓ pStar := by
    have hclos : closure (interior (linearOrderingPolytope n)) = linearOrderingPolytope n := by
      rw [(convex_linearOrderingPolytope n).closure_interior_eq_closure_of_nonempty_interior
        ⟨y₀, hy₀⟩, (isClosed_linearOrderingPolytope n).closure_eq]
    intro y hy
    rw [← hclos] at hy
    have hsub : interior (linearOrderingPolytope n) ⊆ {z : UpperL1Space n | ℓ z ≤ ℓ pStar} :=
      fun z hz ↦ (hℓ z hz).le
    have hclosed : IsClosed {z : UpperL1Space n | ℓ z ≤ ℓ pStar} :=
      isClosed_le ℓ.continuous continuous_const
    exact (closure_minimal hsub hclosed) hy
  have hpStar_hull : pStar ∈ convexHull ℝ (linearOrderingVertices n) := by
    simpa [linearOrderingPolytope_def] using hpStar
  obtain ⟨ι, _, z, w, hzs, hz, hw₀, hw₁, hzsum⟩ :=
    eq_pos_convex_span_of_mem_convexHull hpStar_hull
  have hℓ_z : ∀ i : ι, ℓ (z i) = ℓ pStar := by
    have hdiff_nonneg : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ w i * (ℓ pStar - ℓ (z i)) := by
      intro i _
      exact mul_nonneg (hw₀ i).le
        (sub_nonneg.mpr (hℓ_le (z i)
          (subset_linearOrderingPolytope n (hzs (Set.mem_range_self i)))))
    have hsum_zero : (∑ i : ι, w i * (ℓ pStar - ℓ (z i))) = 0 := by
      calc
        ∑ i : ι, w i * (ℓ pStar - ℓ (z i))
          = (∑ i : ι, w i) * ℓ pStar - ∑ i : ι, w i * ℓ (z i) := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
        _ = 1 * ℓ pStar - ℓ (∑ i : ι, w i • z i) := by
            rw [hw₁, map_sum]
            congr 1
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_smul, smul_eq_mul]
        _ = 0 := by rw [hzsum, one_mul, sub_self]
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hdiff_nonneg).mp hsum_zero
    intro i
    have hi0 := hall i (Finset.mem_univ i)
    have hsub0 : ℓ pStar - ℓ (z i) = 0 := (mul_eq_zero.mp hi0).resolve_left (hw₀ i).ne'
    linarith
  let ℓlin : UpperL1Space n →ₗ[ℝ] ℝ := ℓ.toLinearMap
  have hker_le : vectorSpan ℝ (Set.range z) ≤ LinearMap.ker ℓlin := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro v ⟨a, ⟨i, rfl⟩, b, ⟨j, rfl⟩, rfl⟩
    change ℓ (z i - z j) = 0
    rw [map_sub, hℓ_z i, hℓ_z j, sub_self]
  have hker_lt : LinearMap.ker ℓlin < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun htop ↦ ?_
    have hmem : y₀ - pStar ∈ LinearMap.ker ℓlin := htop.symm ▸ Submodule.mem_top
    have h0 : ℓ (y₀ - pStar) = 0 := hmem
    rw [map_sub] at h0
    linarith
  have hfin_ker : Module.finrank ℝ (LinearMap.ker ℓlin) ≤ n.choose 2 - 1 := by
    have hlt := Submodule.finrank_lt_finrank_of_lt hker_lt
    rw [finrank_top, finrank_upperL1Space] at hlt
    omega
  have hcard : Fintype.card ι ≤ g := by
    calc
      Fintype.card ι ≤ Module.finrank ℝ (vectorSpan ℝ (Set.range z)) + 1 :=
        hz.card_le_finrank_succ
      _ ≤ Module.finrank ℝ (LinearMap.ker ℓlin) + 1 :=
        Nat.add_le_add_right (Submodule.finrank_mono hker_le) 1
      _ ≤ (n.choose 2 - 1) + 1 := Nat.add_le_add_right hfin_ker 1
      _ = n.choose 2 := Nat.sub_add_cancel hchoose_pos
      _ ≤ g := hg
  have hpStar_rest : pStar ∈ restrictedLinearOrderingPolytope n g :=
    mem_restrictedLinearOrderingPolytope_of_card_le hzs (fun i ↦ (hw₀ i).le) hw₁ hzsum hcard
  have hleast_rest : IsLeast ((fun q : UpperL1Space n ↦ ‖q - prefUpperVec C‖) ''
      restrictedLinearOrderingPolytope n g) ‖pStar - prefUpperVec C‖ := by
    refine ⟨⟨pStar, hpStar_rest, rfl⟩, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    exact hleast.2 ⟨q, restrictedLinearOrderingPolytope_subset_linearOrderingPolytope n g hq, rfl⟩
  exact ⟨pStar, hpStar_rest, hleast,
    (upperMixtureL1Opt_eq_sInf_restrictedLinearOrderingPolytope hg1 C).trans hleast_rest.csInf_eq⟩

/-- When `prefUpperVec C ∉ interior (linearOrderingPolytope n)`, `g ≥ n.choose 2` groups already
attain the minimum $\ell_1$ distance to `prefUpperVec C` over the full polytope $\mathcal{P}$. -/
theorem upperMixtureL1Opt_eq_sInf_linearOrderingPolytope_of_notMem_interior {n g : ℕ}
    (hg : n.choose 2 ≤ g) {C : Matrix (Fin n) (Fin n) ℝ}
    (hc : prefUpperVec C ∉ interior (linearOrderingPolytope n)) :
    upperMixtureL1Opt g C =
      sInf ((fun p : UpperL1Space n ↦ ‖p - prefUpperVec C‖) '' linearOrderingPolytope n) := by
  obtain ⟨p, _, hleast, heq⟩ :=
    exists_mem_restrictedLinearOrderingPolytope_norm_sub_eq_of_notMem_interior hg hc
  exact heq.trans hleast.csInf_eq.symm

end CaratheodoryBounds

/-! ### Bridge to compact $L_1$ formulation and $\mathrm{MLOP}_g$ optimal value -/

section FormulationBridge

/-- `upperMixtureL1Obj` coincides definitionally with `mlopL1Obj`. -/
@[simp]
theorem upperMixtureL1Obj_eq_mlopL1Obj {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin g → Fin n → Fin n → ℝ) (ω : Fin g → ℝ) :
    upperMixtureL1Obj C x ω = mlopL1Obj C x ω := by
  rw [upperMixtureL1Obj_def, mlopL1Obj_def]

/-- `upperMixtureL1Opt` coincides with `mlopL1OptVal`. -/
@[simp]
theorem upperMixtureL1Opt_eq_mlopL1OptVal {n : ℕ} (g : ℕ) (C : Matrix (Fin n) (Fin n) ℝ) :
    upperMixtureL1Opt g C = mlopL1OptVal g C := by
  rw [upperMixtureL1Opt_def, mlopL1OptVal_def]
  congr 1
  ext val
  simp only [Set.mem_ofPred_eq, isUpperMLOPFeasible_iff, upperMixtureL1Obj_eq_mlopL1Obj, and_assoc]

/-- Minimizing `mlopL1Obj` over `g ≥ 1` groups equals minimizing the $\ell_1$ distance to
`prefUpperVec C` over the restricted linear ordering polytope $\mathcal{P}_g$. -/
theorem mlopL1OptVal_eq_sInf_restrictedLinearOrderingPolytope {n g : ℕ} (hg : 1 ≤ g)
    (C : Matrix (Fin n) (Fin n) ℝ) :
    mlopL1OptVal g C =
      sInf ((fun p : UpperL1Space n ↦ ‖p - prefUpperVec C‖) ''
        restrictedLinearOrderingPolytope n g) := by
  rw [← upperMixtureL1Opt_eq_mlopL1OptVal]
  exact upperMixtureL1Opt_eq_sInf_restrictedLinearOrderingPolytope hg C

/-- For `g ≥ n.choose 2 + 1`, `mlopL1OptVal g C` equals the minimum $\ell_1$ distance from
`prefUpperVec C` to the full linear ordering polytope $\mathcal{P}$. -/
theorem mlopL1OptVal_eq_sInf_linearOrderingPolytope_of_choose_add_one_le {n g : ℕ}
    (hg : n.choose 2 + 1 ≤ g) (C : Matrix (Fin n) (Fin n) ℝ) :
    mlopL1OptVal g C =
      sInf ((fun p : UpperL1Space n ↦ ‖p - prefUpperVec C‖) '' linearOrderingPolytope n) := by
  rw [← upperMixtureL1Opt_eq_mlopL1OptVal]
  exact upperMixtureL1Opt_eq_sInf_linearOrderingPolytope_of_choose_add_one_le hg C

/-- Stabilization of $\mathrm{MLOP}_g$ for `g ≥ n.choose 2 + 1` on any normalized preference
matrix `C`. -/
theorem mlopOptVal_eq_of_choose_add_one_le {n g : ℕ} (hg : n.choose 2 + 1 ≤ g)
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsNormalizedPrefMatrix C) :
    mlopOptVal g C = mlopOptVal (n.choose 2 + 1) C := by
  have hg1 : 1 ≤ g := by omega
  have hc1 : 1 ≤ n.choose 2 + 1 := by omega
  rw [mlopOptVal_eq_choose_two_sub_mlopL1OptVal hg1 hC,
    mlopOptVal_eq_choose_two_sub_mlopL1OptVal hc1 hC,
    mlopL1OptVal_eq_sInf_linearOrderingPolytope_of_choose_add_one_le hg C,
    mlopL1OptVal_eq_sInf_linearOrderingPolytope_of_choose_add_one_le (le_refl _) C]

/-- When `prefUpperVec C ∉ interior (linearOrderingPolytope n)`, `g ≥ n.choose 2` groups already
attain the minimum $\ell_1$ distance from `prefUpperVec C` to $\mathcal{P}$. -/
theorem mlopL1OptVal_eq_sInf_linearOrderingPolytope_of_notMem_interior {n g : ℕ}
    (hg : n.choose 2 ≤ g) {C : Matrix (Fin n) (Fin n) ℝ}
    (hc : prefUpperVec C ∉ interior (linearOrderingPolytope n)) :
    mlopL1OptVal g C =
      sInf ((fun p : UpperL1Space n ↦ ‖p - prefUpperVec C‖) '' linearOrderingPolytope n) := by
  rw [← upperMixtureL1Opt_eq_mlopL1OptVal]
  exact upperMixtureL1Opt_eq_sInf_linearOrderingPolytope_of_notMem_interior hg hc

/-- When `prefUpperVec C ∉ interior (linearOrderingPolytope n)`, $\mathrm{MLOP}_g$ already
stabilizes at `g = n.choose 2` for any normalized preference matrix `C`. -/
theorem mlopOptVal_eq_of_notMem_interior {n g : ℕ} (hg : n.choose 2 ≤ g)
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsNormalizedPrefMatrix C)
    (hc : prefUpperVec C ∉ interior (linearOrderingPolytope n)) :
    mlopOptVal g C = mlopOptVal (n.choose 2) C := by
  have hn2 : 2 ≤ n := two_le_of_notMem_interior_linearOrderingPolytope hc
  have hchoose_pos : 1 ≤ n.choose 2 := by
    have hn1 : 1 ≤ n - 1 := by omega
    have hmul : 2 ≤ n * (n - 1) := by nlinarith
    rw [Nat.choose_two_right]
    omega
  rw [mlopOptVal_eq_choose_two_sub_mlopL1OptVal (hchoose_pos.trans hg) hC,
    mlopOptVal_eq_choose_two_sub_mlopL1OptVal hchoose_pos hC,
    mlopL1OptVal_eq_sInf_linearOrderingPolytope_of_notMem_interior hg hc,
    mlopL1OptVal_eq_sInf_linearOrderingPolytope_of_notMem_interior (le_refl _) hc]

end FormulationBridge

end Papers.arxiv_2605_14596
