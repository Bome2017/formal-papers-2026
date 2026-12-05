module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wen Xu, Vinayak Jagadish, "Convexity and
   non-Markovianity of Weyl Maps", arXiv:2605.23852 (v1), https://arxiv.org/abs/2605.23852.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2605_23852.PhaseSpaceSubgroups
public import Papers.arxiv_2605_23852.WeylMaps

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Semigroup Properties of Anisotropic and Isotropic Weyl Dynamical Maps

Characterization of one-parameter quantum dynamical semigroup behavior for Weyl dynamical maps
supported on an additive subgroup $G \le \mathbb{Z}_d \times \mathbb{Z}_d$, including the
absence of the semigroup property for anisotropic Weyl maps with at least two distinct
nontrivial eigenvalues and the necessary and sufficient exponential mixing law for isotropic
Weyl maps to generate Markovian semigroups.

## Main declarations

- `Papers.arxiv_2605_23852.weylEigenvalue_eq_sum_sympInner`,
  `Papers.arxiv_2605_23852.ofReal_decayRate_sympInner`,
  `Papers.arxiv_2605_23852.subgroupNonzeroFinset`,
  `Papers.arxiv_2605_23852.mem_subgroupNonzeroFinset`,
  `Papers.arxiv_2605_23852.card_subgroupNonzeroFinset`,
  `Papers.arxiv_2605_23852.subgroupNonzeroFinset_nonempty`:
  symplectic inner-product bridge formulas and nonzero subgroup element finset API.
- `Papers.arxiv_2605_23852.anisoWeights`, `Papers.arxiv_2605_23852.anisoWeylMap`,
  `Papers.arxiv_2605_23852.anisoWeylMap_apply`,
  `Papers.arxiv_2605_23852.anisoWeylMap_isCPTP`,
  `Papers.arxiv_2605_23852.anisoBeta`,
  `Papers.arxiv_2605_23852.weylEigenvalue_anisoWeights`,
  `Papers.arxiv_2605_23852.nonuniform_of_two_distinct_nontrivial_eigenvalues`,
  `Papers.arxiv_2605_23852.no_semigroup_anisotropic`,
  `Papers.arxiv_2605_23852.not_exists_superopExp_anisoWeylMap`:
  anisotropic Weyl dynamical maps, spectral formula, non-uniformity deduction, and impossibility
  of forming a quantum dynamical semigroup.
- `Papers.arxiv_2605_23852.isoWeights`, `Papers.arxiv_2605_23852.isoWeylMap`,
  `Papers.arxiv_2605_23852.isoWeylMap_apply`, `Papers.arxiv_2605_23852.isoWeylMap_isCPTP`,
  `Papers.arxiv_2605_23852.weylEigenvalue_isoWeights`,
  `Papers.arxiv_2605_23852.weylEigenvalue_isoWeights_of_mem_sympDual`,
  `Papers.arxiv_2605_23852.weylEigenvalue_isoWeights_of_not_mem_sympDual`,
  `Papers.arxiv_2605_23852.exists_not_mem_sympDual`,
  `Papers.arxiv_2605_23852.isoWeightsDeriv`, `Papers.arxiv_2605_23852.hasDerivAt_isoWeights`,
  `Papers.arxiv_2605_23852.decayRate_isoWeights`,
  `Papers.arxiv_2605_23852.decayRate_isoWeights_of_mem`,
  `Papers.arxiv_2605_23852.decayRate_isoWeights_of_not_mem`,
  `Papers.arxiv_2605_23852.isoSemigroupParam`,
  `Papers.arxiv_2605_23852.isoWeylMap_eq_superopExp`,
  `Papers.arxiv_2605_23852.isMarkovianSemigroup_isoWeylMap_of_nonneg`,
  `Papers.arxiv_2605_23852.isWeylMarkovian_isoWeylMap_of_nonneg`,
  `Papers.arxiv_2605_23852.isoWeylMap_semigroup_iff`,
  `Papers.arxiv_2605_23852.isoWeylMap_nontrivial_semigroup_iff`:
  isotropic Weyl dynamical maps, spectral and GKLS decay-rate formulas, QDS exponential
  representation, and exact necessary and sufficient semigroup conditions.

## Source correspondence

Corresponds to `Final.tex` (`arXiv:2605.23852v1`, Section III
and Appendices C–D):
- `\label{prop:no_semigroup_anisotropic}` (Eq. `\eqref{anisotropic proportional map}` and
  Appendix `\label{sec:Appendix:ani-pro_map}`): `anisoWeights`, `anisoWeylMap`,
  `anisoWeylMap_apply`, `anisoWeylMap_isCPTP`, `anisoBeta`, `weylEigenvalue_anisoWeights`,
  `nonuniform_of_two_distinct_nontrivial_eigenvalues`, `no_semigroup_anisotropic`,
  `not_exists_superopExp_anisoWeylMap`.
- `\label{Prop1-weyl-semigroup-condition}` (Eq. `\eqref{three-types-Weyl-maps}` and
  Appendix `\label{Prop:Marovian semigroup}`, Eq. `\eqref{eq:general_gamma_pt}`): `isoWeights`,
  `isoWeylMap`, `isoWeylMap_apply`, `isoWeylMap_isCPTP`, `weylEigenvalue_isoWeights`,
  `exists_not_mem_sympDual`, `isoWeightsDeriv`, `hasDerivAt_isoWeights`, `decayRate_isoWeights`,
  `isoSemigroupParam`, `isoWeylMap_eq_superopExp`,
  `isMarkovianSemigroup_isoWeylMap_of_nonneg`, `isWeylMarkovian_isoWeylMap_of_nonneg`,
  `isoWeylMap_semigroup_iff`, `isoWeylMap_nontrivial_semigroup_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_23852

open Matrix

/-! ### 1. Symplectic inner-product bridge and subgroup finset helpers -/

section BridgeAndFinset

/-- Rewrite `weylEigenvalue d p v` in terms of `sympInner`. -/
theorem weylEigenvalue_eq_sum_sympInner (d : ℕ) [NeZero d] (p : PhaseSpace d → ℝ)
    (v : PhaseSpace d) :
    weylEigenvalue d p v =
      ∑ u : PhaseSpace d, WeylHeisenberg.rootOfUnity (sympInner u v) * (p u : ℂ) := by
  rw [weylEigenvalue_def]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [sympInner_def]

/-- Rewrite the complex-coerced GKLS decay rate `decayRate d p p' α` using `sympInner`. -/
theorem ofReal_decayRate_sympInner (d : ℕ) [NeZero d] (p p' : PhaseSpace d → ℝ)
    (α : PhaseSpace d) :
    (decayRate d p p' α : ℂ) =
      (1 / (d : ℂ) ^ 2) * ∑ v : PhaseSpace d,
        WeylHeisenberg.rootOfUnity (-sympInner α v) * genEigenvalue d p p' v := by
  rw [ofReal_decayRate]
  congr 1
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [sympInner_def]

/-- Finset of nonzero elements of an additive subgroup $G \le \mathbb{Z}_d \times \mathbb{Z}_d$. -/
noncomputable def subgroupNonzeroFinset {d : ℕ} [NeZero d]
    (G : AddSubgroup (PhaseSpace d)) : Finset (PhaseSpace d) := by
  classical
  exact (Finset.univ.filter fun u : PhaseSpace d ↦ u ∈ G).erase 0

/-- Membership characterization for `subgroupNonzeroFinset G`. -/
@[simp, grind =]
theorem mem_subgroupNonzeroFinset {d : ℕ} [NeZero d]
    {G : AddSubgroup (PhaseSpace d)} {u : PhaseSpace d} :
    u ∈ subgroupNonzeroFinset G ↔ u ∈ G ∧ u ≠ 0 := by
  classical
  simp [subgroupNonzeroFinset, and_comm]

/-- Cardinality of `subgroupNonzeroFinset G` equals `Nat.card G - 1`. -/
theorem card_subgroupNonzeroFinset {d : ℕ} [NeZero d] (G : AddSubgroup (PhaseSpace d)) :
    (subgroupNonzeroFinset G).card = Nat.card G - 1 := by
  classical
  have hcard : (Finset.univ.filter fun u : PhaseSpace d ↦ u ∈ G).card = Nat.card G := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h0 : (0 : PhaseSpace d) ∈ Finset.univ.filter (fun u : PhaseSpace d ↦ u ∈ G) := by simp
  have hsub : subgroupNonzeroFinset G =
      (Finset.univ.filter fun u : PhaseSpace d ↦ u ∈ G).erase 0 := by
    ext u
    simp [mem_subgroupNonzeroFinset, and_comm]
  rw [hsub, Finset.card_erase_of_mem h0, hcard]

/-- Whenever `2 ≤ Nat.card G`, `subgroupNonzeroFinset G` is nonempty. -/
theorem subgroupNonzeroFinset_nonempty {d : ℕ} [NeZero d]
    {G : AddSubgroup (PhaseSpace d)} (hG : 2 ≤ Nat.card G) :
    (subgroupNonzeroFinset G).Nonempty := by
  rw [← Finset.card_pos, card_subgroupNonzeroFinset]
  omega

private lemma weylOp_ne_zero (d : ℕ) [NeZero d] (v : PhaseSpace d) :
    weylOp d v ≠ 0 := by
  intro h
  have h1 := congrArg (fun M : Matrix (ZMod d) (ZMod d) ℂ ↦ M 0 0)
    (weylOp_mul_conjTranspose_self d v)
  rw [h, Matrix.zero_mul] at h1
  simp at h1

private lemma sum_subgroupNonzero_rootOfUnity {d : ℕ} [NeZero d]
    (G : AddSubgroup (PhaseSpace d)) (v : PhaseSpace d) [Decidable (v ∈ sympDual G)] :
    ∑ u ∈ subgroupNonzeroFinset G, WeylHeisenberg.rootOfUnity (sympInner u v) =
      if v ∈ sympDual G then (Nat.card G : ℂ) - 1 else -1 := by
  classical
  let _ := Fintype.ofFinite G
  have hsub : (∑ u : G, WeylHeisenberg.rootOfUnity (sympInner u.1 v)) =
      ∑ u ∈ Finset.univ.filter (fun u : PhaseSpace d ↦ u ∈ G),
        WeylHeisenberg.rootOfUnity (sympInner u v) := by
    rw [← Finset.sum_coe_sort (Finset.univ.filter fun u : PhaseSpace d ↦ u ∈ G)]
    exact Fintype.sum_equiv (Equiv.subtypeEquiv (Equiv.refl _) fun _ ↦ by simp) _ _ fun _ ↦ rfl
  have h0 : (0 : PhaseSpace d) ∈ Finset.univ.filter (fun u : PhaseSpace d ↦ u ∈ G) := by simp
  have herase : (Finset.univ.filter fun u : PhaseSpace d ↦ u ∈ G).erase 0 =
      subgroupNonzeroFinset G := by
    ext u; simp [mem_subgroupNonzeroFinset, and_comm]
  have hsplit : (∑ u ∈ Finset.univ.filter (fun u : PhaseSpace d ↦ u ∈ G),
        WeylHeisenberg.rootOfUnity (sympInner u v)) =
      1 + ∑ u ∈ subgroupNonzeroFinset G, WeylHeisenberg.rootOfUnity (sympInner u v) := by
    rw [← Finset.add_sum_erase _ _ h0, herase, sympInner_zero_left,
      WeylHeisenberg.rootOfUnity_zero]
  have horth := sum_rootOfUnity_sympInner_subgroup G v
  rw [hsub, hsplit] at horth
  by_cases hv : v ∈ sympDual G
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hv))] at horth ⊢
    linear_combination horth
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hv h))] at horth ⊢
    linear_combination horth

end BridgeAndFinset

/-! ### 2. Anisotropic Weyl maps and absence of the semigroup property -/

section AnisotropicWeylMaps

/-- Weight vector on `PhaseSpace d` for an anisotropic Weyl dynamical map supported on `G` with
mixing parameter `p` and relative weights `w`. -/
noncomputable def anisoWeights (d : ℕ) (G : AddSubgroup (PhaseSpace d))
    (w : PhaseSpace d → ℝ) (p : ℝ) : PhaseSpace d → ℝ := by
  classical
  exact fun u ↦ if u = 0 then 1 - p else if u ∈ G then p * w u else 0

/-- Definitional expansion of `anisoWeights`. -/
theorem anisoWeights_def (d : ℕ) (G : AddSubgroup (PhaseSpace d))
    (w : PhaseSpace d → ℝ) (p : ℝ) :
    anisoWeights d G w p =
      (by classical exact fun u ↦ if u = 0 then 1 - p else if u ∈ G then p * w u else 0) :=
  rfl

/-- Evaluation of `anisoWeights` at `0`. -/
@[simp]
theorem anisoWeights_zero (d : ℕ) (G : AddSubgroup (PhaseSpace d))
    (w : PhaseSpace d → ℝ) (p : ℝ) :
    anisoWeights d G w p 0 = 1 - p := by
  classical
  simp [anisoWeights]

/-- Evaluation of `anisoWeights` at a nonzero element of `G`. -/
theorem anisoWeights_of_mem_ne_zero {d : ℕ} {G : AddSubgroup (PhaseSpace d)}
    (w : PhaseSpace d → ℝ) (p : ℝ) {u : PhaseSpace d} (huG : u ∈ G) (hu0 : u ≠ 0) :
    anisoWeights d G w p u = p * w u := by
  classical
  simp [anisoWeights, hu0, huG]

/-- Evaluation of `anisoWeights` outside `G`. -/
theorem anisoWeights_of_not_mem {d : ℕ} {G : AddSubgroup (PhaseSpace d)}
    (w : PhaseSpace d → ℝ) (p : ℝ) {u : PhaseSpace d} (huG : u ∉ G) :
    anisoWeights d G w p u = 0 := by
  classical
  have hu0 : u ≠ 0 := fun h ↦ huG (h ▸ G.zero_mem)
  simp [anisoWeights, hu0, huG]

/-- Total weight sum of `anisoWeights d G w r` equals `1` when `w` is normalized on `G \ {0}`. -/
theorem sum_anisoWeights (d : ℕ) [NeZero d] (G : AddSubgroup (PhaseSpace d))
    {w : PhaseSpace d → ℝ} (hw_sum : ∑ u ∈ subgroupNonzeroFinset G, w u = 1) (r : ℝ) :
    ∑ u : PhaseSpace d, anisoWeights d G w r u = 1 := by
  classical
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : PhaseSpace d)),
    anisoWeights_zero]
  have hsum_erase : (∑ u ∈ Finset.univ.erase (0 : PhaseSpace d), anisoWeights d G w r u) =
      ∑ u ∈ subgroupNonzeroFinset G, r * w u := by
    have h1 : (∑ u ∈ Finset.univ.erase (0 : PhaseSpace d), anisoWeights d G w r u) =
        ∑ u ∈ Finset.univ.erase (0 : PhaseSpace d), if u ∈ G then r * w u else 0 := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
      split_ifs with huG
      · exact anisoWeights_of_mem_ne_zero w r huG hu0
      · exact anisoWeights_of_not_mem w r huG
    rw [h1, ← Finset.sum_filter]
    congr 1
    ext u
    simp [mem_subgroupNonzeroFinset, and_comm]
  rw [hsum_erase, ← Finset.mul_sum, hw_sum, mul_one]
  ring

/-- Time-dependent anisotropic Weyl dynamical map
$\mathcal{E}_{\mathrm{aniso}}(t)(\rho) = (1 - p(t))\rho +
p(t)\sum_{u \in G \setminus \{0\}} w_u U_u \rho U_u^\dagger$. -/
noncomputable def anisoWeylMap (d : ℕ) [NeZero d] (G : AddSubgroup (PhaseSpace d))
    (w : PhaseSpace d → ℝ) (p : ℝ → ℝ) (t : ℝ) :
    Module.End ℂ (Matrix (ZMod d) (ZMod d) ℂ) :=
  weylMap d (anisoWeights d G w (p t))

/-- Definitional expansion of `anisoWeylMap`. -/
theorem anisoWeylMap_def (d : ℕ) [NeZero d] (G : AddSubgroup (PhaseSpace d))
    (w : PhaseSpace d → ℝ) (p : ℝ → ℝ) (t : ℝ) :
    anisoWeylMap d G w p t = weylMap d (anisoWeights d G w (p t)) := rfl

/-- Explicit Kraus-like expansion of `anisoWeylMap d G w p t` on an operator `ρ`. -/
theorem anisoWeylMap_apply (d : ℕ) [NeZero d] (G : AddSubgroup (PhaseSpace d))
    (w : PhaseSpace d → ℝ) (p : ℝ → ℝ) (t : ℝ) (ρ : Matrix (ZMod d) (ZMod d) ℂ) :
    anisoWeylMap d G w p t ρ =
      (1 - (p t : ℂ)) • ρ +
        (p t : ℂ) • ∑ u ∈ subgroupNonzeroFinset G,
          (w u : ℂ) • (weylOp d u * ρ * (weylOp d u)ᴴ) := by
  classical
  rw [anisoWeylMap_def, weylMap_apply,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : PhaseSpace d)),
    anisoWeights_zero, weylOp_zero, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul,
    Complex.ofReal_sub, Complex.ofReal_one]
  congr 1
  have hsum : (∑ u ∈ Finset.univ.erase (0 : PhaseSpace d),
        (anisoWeights d G w (p t) u : ℂ) • (weylOp d u * ρ * (weylOp d u)ᴴ)) =
      ∑ u ∈ Finset.univ.erase (0 : PhaseSpace d),
        if u ∈ G then (p t : ℂ) • ((w u : ℂ) • (weylOp d u * ρ * (weylOp d u)ᴴ)) else 0 := by
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
    split_ifs with huG
    · rw [anisoWeights_of_mem_ne_zero w (p t) huG hu0, Complex.ofReal_mul, smul_smul]
    · rw [anisoWeights_of_not_mem w (p t) huG, Complex.ofReal_zero, zero_smul]
  rw [hsum, ← Finset.sum_filter, ← Finset.smul_sum]
  congr 2
  ext u
  simp [mem_subgroupNonzeroFinset, and_comm]

/-- Complete positivity and trace preservation of `anisoWeylMap d G w p t` for normalized
nonnegative relative weights `w` and `0 ≤ p t ≤ 1`. -/
theorem anisoWeylMap_isCPTP (d : ℕ) [NeZero d] (G : AddSubgroup (PhaseSpace d))
    {w : PhaseSpace d → ℝ} (hw_nonneg : ∀ u ∈ subgroupNonzeroFinset G, 0 ≤ w u)
    (hw_sum : ∑ u ∈ subgroupNonzeroFinset G, w u = 1)
    {p : ℝ → ℝ} {t : ℝ} (hp0 : 0 ≤ p t) (hp1 : p t ≤ 1) :
    Matrix.IsCPTP (anisoWeylMap d G w p t) := by
  refine weylMap_isCPTP d (fun u ↦ ?_) (sum_anisoWeights d G hw_sum (p t))
  by_cases hu0 : u = 0
  · subst hu0; rw [anisoWeights_zero]; exact sub_nonneg.mpr hp1
  · by_cases huG : u ∈ G
    · rw [anisoWeights_of_mem_ne_zero w (p t) huG hu0]
      exact mul_nonneg hp0 (hw_nonneg u (mem_subgroupNonzeroFinset.mpr ⟨huG, hu0⟩))
    · rw [anisoWeights_of_not_mem w (p t) huG]

/-- Spectral sensitivity coefficient
$\beta_v = 1 - \sum_{u \in G \setminus \{0\}} w_u \omega^{u \wedge v}$
for an anisotropic Weyl map. -/
noncomputable def anisoBeta (d : ℕ) [NeZero d] (G : AddSubgroup (PhaseSpace d))
    (w : PhaseSpace d → ℝ) (v : PhaseSpace d) : ℂ :=
  1 - ∑ u ∈ subgroupNonzeroFinset G, WeylHeisenberg.rootOfUnity (sympInner u v) * (w u : ℂ)

/-- Definitional expansion of `anisoBeta`. -/
theorem anisoBeta_def (d : ℕ) [NeZero d] (G : AddSubgroup (PhaseSpace d))
    (w : PhaseSpace d → ℝ) (v : PhaseSpace d) :
    anisoBeta d G w v =
      1 - ∑ u ∈ subgroupNonzeroFinset G, WeylHeisenberg.rootOfUnity (sympInner u v) * (w u : ℂ) :=
  rfl

/-- Eigenvalue formula $\lambda_v = 1 - \beta_v r$ for `anisoWeights d G w r`. -/
theorem weylEigenvalue_anisoWeights (d : ℕ) [NeZero d] (G : AddSubgroup (PhaseSpace d))
    {w : PhaseSpace d → ℝ} (hw_sum : ∑ u ∈ subgroupNonzeroFinset G, w u = 1)
    (r : ℝ) (v : PhaseSpace d) :
    weylEigenvalue d (anisoWeights d G w r) v = 1 - anisoBeta d G w v * (r : ℂ) := by
  classical
  rw [weylEigenvalue_eq_one_sub_sum_add d (sum_anisoWeights d G hw_sum r) v]
  have hfilter : (Finset.univ.erase (0 : PhaseSpace d)).filter (fun u ↦ u ∈ G) =
      subgroupNonzeroFinset G := by
    ext u; simp [mem_subgroupNonzeroFinset, and_comm]
  have hsum1 : (∑ u ∈ Finset.univ.erase (0 : PhaseSpace d),
        (anisoWeights d G w r u : ℂ)) = (r : ℂ) := by
    have h1 : (∑ u ∈ Finset.univ.erase (0 : PhaseSpace d),
          (anisoWeights d G w r u : ℂ)) =
        ∑ u ∈ Finset.univ.erase (0 : PhaseSpace d), if u ∈ G then (r : ℂ) * (w u : ℂ) else 0 := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
      split_ifs with huG
      · rw [anisoWeights_of_mem_ne_zero w r huG hu0, Complex.ofReal_mul]
      · rw [anisoWeights_of_not_mem w r huG, Complex.ofReal_zero]
    rw [h1, ← Finset.sum_filter, hfilter, ← Finset.mul_sum, ← Complex.ofReal_sum, hw_sum,
      Complex.ofReal_one, mul_one]
  have hsum2 : (∑ u ∈ Finset.univ.erase (0 : PhaseSpace d),
        WeylHeisenberg.rootOfUnity (u.2 * v.1 - u.1 * v.2) *
          (anisoWeights d G w r u : ℂ)) =
      (r : ℂ) * ∑ u ∈ subgroupNonzeroFinset G,
        WeylHeisenberg.rootOfUnity (sympInner u v) * (w u : ℂ) := by
    have h1 : (∑ u ∈ Finset.univ.erase (0 : PhaseSpace d),
          WeylHeisenberg.rootOfUnity (u.2 * v.1 - u.1 * v.2) *
            (anisoWeights d G w r u : ℂ)) =
        ∑ u ∈ Finset.univ.erase (0 : PhaseSpace d),
          if u ∈ G then (r : ℂ) * (WeylHeisenberg.rootOfUnity (sympInner u v) * (w u : ℂ))
          else 0 := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
      split_ifs with huG
      · rw [anisoWeights_of_mem_ne_zero w r huG hu0, sympInner_def, Complex.ofReal_mul]
        ring
      · rw [anisoWeights_of_not_mem w r huG, Complex.ofReal_zero, mul_zero]
    rw [h1, ← Finset.sum_filter, hfilter, ← Finset.mul_sum]
  rw [hsum1, hsum2, anisoBeta_def]
  ring

/-- Existence of two distinct nontrivial eigenvalues forces the relative weight distribution `w` on
`subgroupNonzeroFinset G` to be non-uniform. -/
theorem nonuniform_of_two_distinct_nontrivial_eigenvalues (d : ℕ) [NeZero d]
    (G : AddSubgroup (PhaseSpace d)) {w : PhaseSpace d → ℝ}
    (hw_sum : ∑ u ∈ subgroupNonzeroFinset G, w u = 1)
    (r : ℝ) {a b : PhaseSpace d}
    (ha : weylEigenvalue d (anisoWeights d G w r) a ≠ 1)
    (hb : weylEigenvalue d (anisoWeights d G w r) b ≠ 1)
    (hab : weylEigenvalue d (anisoWeights d G w r) a ≠
      weylEigenvalue d (anisoWeights d G w r) b) :
    ¬ ∀ u ∈ subgroupNonzeroFinset G, w u = 1 / ((Nat.card G : ℝ) - 1) := by
  classical
  intro hunif
  rw [weylEigenvalue_anisoWeights d G hw_sum r a] at ha hab
  rw [weylEigenvalue_anisoWeights d G hw_sum r b] at hb hab
  have hr : (r : ℂ) ≠ 0 := by
    intro hr0
    apply ha
    rw [hr0, mul_zero, sub_zero]
  have hβa : anisoBeta d G w a ≠ 0 := fun h0 ↦ ha (by rw [h0, zero_mul, sub_zero])
  have hβb : anisoBeta d G w b ≠ 0 := fun h0 ↦ hb (by rw [h0, zero_mul, sub_zero])
  have hβab : anisoBeta d G w a ≠ anisoBeta d G w b := fun heq ↦ hab (by rw [heq])
  have hcard_ne : ((Nat.card G : ℝ) - 1) ≠ 0 := by
    intro h0
    have hsum0 : ∑ u ∈ subgroupNonzeroFinset G, w u = 0 := by
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      rw [hunif u hu, h0, div_zero]
    linarith [hw_sum]
  have hβ_eval (v : PhaseSpace d) :
      anisoBeta d G w v =
        1 - (1 / ((Nat.card G : ℂ) - 1)) *
          ∑ u ∈ subgroupNonzeroFinset G, WeylHeisenberg.rootOfUnity (sympInner u v) := by
    rw [anisoBeta_def]
    congr 1
    have hterm : ∑ u ∈ subgroupNonzeroFinset G,
          WeylHeisenberg.rootOfUnity (sympInner u v) * (w u : ℂ) =
        ∑ u ∈ subgroupNonzeroFinset G,
          (1 / ((Nat.card G : ℂ) - 1)) * WeylHeisenberg.rootOfUnity (sympInner u v) := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [hunif u hu]
      push_cast
      ring
    rw [hterm, ← Finset.mul_sum]
  have hcardC : ((Nat.card G : ℂ) - 1) ≠ 0 := by
    exact_mod_cast hcard_ne
  have hnot_dual (v : PhaseSpace d) (hβ : anisoBeta d G w v ≠ 0) : v ∉ sympDual G := by
    intro hv
    apply hβ
    rw [hβ_eval v, sum_subgroupNonzero_rootOfUnity G v,
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h hv)), one_div, inv_mul_cancel₀ hcardC, sub_self]
  have ha_not := hnot_dual a hβa
  have hb_not := hnot_dual b hβb
  apply hβab
  rw [hβ_eval a, hβ_eval b, sum_subgroupNonzero_rootOfUnity G a,
    sum_subgroupNonzero_rootOfUnity G b,
    ite_eq_right_iff.mpr (fun h ↦ False.elim (ha_not h)),
    ite_eq_right_iff.mpr (fun h ↦ False.elim (hb_not h))]

/-- An anisotropic Weyl map family possessing two distinct nontrivial eigenvalues at some `t₀ ≥ 0`
cannot form a one-parameter quantum semigroup. -/
theorem no_semigroup_anisotropic (d : ℕ) [NeZero d] (G : AddSubgroup (PhaseSpace d))
    (w : PhaseSpace d → ℝ) (p : ℝ → ℝ)
    (hw_sum : ∑ u ∈ subgroupNonzeroFinset G, w u = 1)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {a b : PhaseSpace d}
    (ha : weylEigenvalue d (anisoWeights d G w (p t₀)) a ≠ 1)
    (hb : weylEigenvalue d (anisoWeights d G w (p t₀)) b ≠ 1)
    (hab : weylEigenvalue d (anisoWeights d G w (p t₀)) a ≠
      weylEigenvalue d (anisoWeights d G w (p t₀)) b) :
    ¬ IsQuantumSemigroup (anisoWeylMap d G w p) := by
  rintro ⟨_, hmul⟩
  have heig_mul (v : PhaseSpace d) :
      weylEigenvalue d (anisoWeights d G w (p (t₀ + t₀))) v =
        weylEigenvalue d (anisoWeights d G w (p t₀)) v *
          weylEigenvalue d (anisoWeights d G w (p t₀)) v := by
    have hcomp := congrArg (fun Φ ↦ Φ (weylOp d v)) (hmul t₀ t₀ ht₀ ht₀)
    change anisoWeylMap d G w p (t₀ + t₀) (weylOp d v) =
      anisoWeylMap d G w p t₀ (anisoWeylMap d G w p t₀ (weylOp d v)) at hcomp
    simp only [anisoWeylMap_def, weylMap_apply_weylOp, map_smul, smul_smul] at hcomp
    have hsub : (weylEigenvalue d (anisoWeights d G w (p (t₀ + t₀))) v -
        weylEigenvalue d (anisoWeights d G w (p t₀)) v *
          weylEigenvalue d (anisoWeights d G w (p t₀)) v) • weylOp d v = 0 := by
      rw [sub_smul, hcomp, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (weylOp_ne_zero d v))
  have ha2 := heig_mul a
  have hb2 := heig_mul b
  rw [weylEigenvalue_anisoWeights d G hw_sum (p t₀) a] at ha hab
  rw [weylEigenvalue_anisoWeights d G hw_sum (p t₀) b] at hb hab
  rw [weylEigenvalue_anisoWeights d G hw_sum (p (t₀ + t₀)) a,
    weylEigenvalue_anisoWeights d G hw_sum (p t₀) a] at ha2
  rw [weylEigenvalue_anisoWeights d G hw_sum (p (t₀ + t₀)) b,
    weylEigenvalue_anisoWeights d G hw_sum (p t₀) b] at hb2
  have hp0 : (p t₀ : ℂ) ≠ 0 := fun h0 ↦ ha (by rw [h0, mul_zero, sub_zero])
  have hβa : anisoBeta d G w a ≠ 0 := fun h0 ↦ ha (by rw [h0, zero_mul, sub_zero])
  have hβb : anisoBeta d G w b ≠ 0 := fun h0 ↦ hb (by rw [h0, zero_mul, sub_zero])
  have hβab : anisoBeta d G w a - anisoBeta d G w b ≠ 0 :=
    sub_ne_zero.mpr fun heq ↦ hab (by rw [heq])
  have hpoly : anisoBeta d G w a * anisoBeta d G w b *
      (anisoBeta d G w a - anisoBeta d G w b) * (p t₀ : ℂ) ^ 2 = 0 := by
    linear_combination anisoBeta d G w a * hb2 - anisoBeta d G w b * ha2
  have hprod_ne : anisoBeta d G w a * anisoBeta d G w b *
      (anisoBeta d G w a - anisoBeta d G w b) * (p t₀ : ℂ) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hβa hβb) hβab) (pow_ne_zero 2 hp0)
  exact hprod_ne hpoly

/-- Corollary of `no_semigroup_anisotropic`: no time-independent generator `ℒ` can realize an
anisotropic Weyl map family with two distinct nontrivial eigenvalues via `Matrix.superopExp`. -/
theorem not_exists_superopExp_anisoWeylMap (d : ℕ) [NeZero d]
    (G : AddSubgroup (PhaseSpace d)) (w : PhaseSpace d → ℝ) (p : ℝ → ℝ)
    (hw_sum : ∑ u ∈ subgroupNonzeroFinset G, w u = 1)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {a b : PhaseSpace d}
    (ha : weylEigenvalue d (anisoWeights d G w (p t₀)) a ≠ 1)
    (hb : weylEigenvalue d (anisoWeights d G w (p t₀)) b ≠ 1)
    (hab : weylEigenvalue d (anisoWeights d G w (p t₀)) a ≠
      weylEigenvalue d (anisoWeights d G w (p t₀)) b) :
    ¬ ∃ ℒ, ∀ t ≥ 0, anisoWeylMap d G w p t = Matrix.superopExp t ℒ := by
  rintro ⟨ℒ, hℒ⟩
  refine no_semigroup_anisotropic d G w p hw_sum ht₀ ha hb hab ⟨?_, ?_⟩
  · rw [hℒ 0 le_rfl, Matrix.superopExp_zero]
  · intro s t hs ht
    rw [hℒ (s + t) (add_nonneg hs ht), Matrix.superopExp_add, hℒ s hs, hℒ t ht]

end AnisotropicWeylMaps

/-! ### 3. Isotropic Weyl maps and Markovian semigroup characterization -/

section IsotropicWeylMaps

/-- Weight vector on `PhaseSpace d` for an isotropic Weyl dynamical map supported on `G` with
mixing parameter `p`. -/
noncomputable def isoWeights (d : ℕ) (G : AddSubgroup (PhaseSpace d)) (p : ℝ) :
    PhaseSpace d → ℝ := by
  classical
  exact fun u ↦ if u = 0 then 1 - p else if u ∈ G then p / ((Nat.card G : ℝ) - 1) else 0

/-- Definitional expansion of `isoWeights`. -/
theorem isoWeights_def (d : ℕ) (G : AddSubgroup (PhaseSpace d)) (p : ℝ) :
    isoWeights d G p =
      (by classical
        exact fun u ↦ if u = 0 then 1 - p else if u ∈ G then p / ((Nat.card G : ℝ) - 1) else 0) :=
  rfl

/-- Evaluation of `isoWeights` at `0`. -/
@[simp]
theorem isoWeights_zero (d : ℕ) (G : AddSubgroup (PhaseSpace d)) (p : ℝ) :
    isoWeights d G p 0 = 1 - p := by
  classical
  simp [isoWeights]

/-- Evaluation of `isoWeights` at a nonzero element of `G`. -/
theorem isoWeights_of_mem_ne_zero {d : ℕ} {G : AddSubgroup (PhaseSpace d)} (p : ℝ)
    {u : PhaseSpace d} (huG : u ∈ G) (hu0 : u ≠ 0) :
    isoWeights d G p u = p / ((Nat.card G : ℝ) - 1) := by
  classical
  simp [isoWeights, hu0, huG]

/-- Evaluation of `isoWeights` outside `G`. -/
theorem isoWeights_of_not_mem {d : ℕ} {G : AddSubgroup (PhaseSpace d)} (p : ℝ)
    {u : PhaseSpace d} (huG : u ∉ G) :
    isoWeights d G p u = 0 := by
  classical
  have hu0 : u ≠ 0 := fun h ↦ huG (h ▸ G.zero_mem)
  simp [isoWeights, hu0, huG]

/-- Total weight sum of `isoWeights d G r` equals `1` when `2 ≤ Nat.card G`. -/
theorem sum_isoWeights (d : ℕ) [NeZero d] {G : AddSubgroup (PhaseSpace d)}
    (hG : 2 ≤ Nat.card G) (r : ℝ) :
    ∑ u : PhaseSpace d, isoWeights d G r u = 1 := by
  classical
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : PhaseSpace d)),
    isoWeights_zero]
  have hsum_erase : (∑ u ∈ Finset.univ.erase (0 : PhaseSpace d), isoWeights d G r u) =
      ∑ _u ∈ subgroupNonzeroFinset G, r / ((Nat.card G : ℝ) - 1) := by
    have h1 : (∑ u ∈ Finset.univ.erase (0 : PhaseSpace d), isoWeights d G r u) =
        ∑ u ∈ Finset.univ.erase (0 : PhaseSpace d),
          if u ∈ G then r / ((Nat.card G : ℝ) - 1) else 0 := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
      split_ifs with huG
      · exact isoWeights_of_mem_ne_zero r huG hu0
      · exact isoWeights_of_not_mem r huG
    rw [h1, ← Finset.sum_filter]
    congr 1
    ext u
    simp [mem_subgroupNonzeroFinset, and_comm]
  have hcard : ((subgroupNonzeroFinset G).card : ℝ) = (Nat.card G : ℝ) - 1 := by
    rw [card_subgroupNonzeroFinset, Nat.cast_sub (by omega), Nat.cast_one]
  have hne : (Nat.card G : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (Nat.card G : ℝ) := by exact_mod_cast hG
    linarith
  rw [hsum_erase, Finset.sum_const, nsmul_eq_mul, hcard, mul_div_cancel₀ _ hne]
  ring

/-- Time-dependent isotropic Weyl dynamical map
$\mathcal{E}_{\mathrm{iso}}(t)(\rho) = (1 - p(t))\rho +
\frac{p(t)}{|G| - 1}\sum_{u \in G \setminus \{0\}} U_u \rho U_u^\dagger$. -/
noncomputable def isoWeylMap (d : ℕ) [NeZero d] (G : AddSubgroup (PhaseSpace d))
    (p : ℝ → ℝ) (t : ℝ) :
    Module.End ℂ (Matrix (ZMod d) (ZMod d) ℂ) :=
  weylMap d (isoWeights d G (p t))

/-- Definitional expansion of `isoWeylMap`. -/
theorem isoWeylMap_def (d : ℕ) [NeZero d] (G : AddSubgroup (PhaseSpace d))
    (p : ℝ → ℝ) (t : ℝ) :
    isoWeylMap d G p t = weylMap d (isoWeights d G (p t)) := rfl

/-- Explicit Kraus-like expansion of `isoWeylMap d G p t` on an operator `ρ`. -/
theorem isoWeylMap_apply (d : ℕ) [NeZero d] (G : AddSubgroup (PhaseSpace d))
    (p : ℝ → ℝ) (t : ℝ) (ρ : Matrix (ZMod d) (ZMod d) ℂ) :
    isoWeylMap d G p t ρ =
      (1 - (p t : ℂ)) • ρ +
        ((p t : ℂ) / ((Nat.card G : ℂ) - 1)) •
          ∑ u ∈ subgroupNonzeroFinset G, weylOp d u * ρ * (weylOp d u)ᴴ := by
  classical
  rw [isoWeylMap_def, weylMap_apply,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : PhaseSpace d)),
    isoWeights_zero, weylOp_zero, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul,
    Complex.ofReal_sub, Complex.ofReal_one]
  congr 1
  have hsum : (∑ u ∈ Finset.univ.erase (0 : PhaseSpace d),
        (isoWeights d G (p t) u : ℂ) • (weylOp d u * ρ * (weylOp d u)ᴴ)) =
      ∑ u ∈ Finset.univ.erase (0 : PhaseSpace d),
        if u ∈ G then ((p t : ℂ) / ((Nat.card G : ℂ) - 1)) •
          (weylOp d u * ρ * (weylOp d u)ᴴ) else 0 := by
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
    split_ifs with huG
    · rw [isoWeights_of_mem_ne_zero (p t) huG hu0]
      push_cast
      rfl
    · rw [isoWeights_of_not_mem (p t) huG, Complex.ofReal_zero, zero_smul]
  rw [hsum, ← Finset.sum_filter, ← Finset.smul_sum]
  congr 2
  ext u
  simp [mem_subgroupNonzeroFinset, and_comm]

/-- Complete positivity and trace preservation of `isoWeylMap d G p t` when `2 ≤ Nat.card G` and
`0 ≤ p t ≤ 1`. -/
theorem isoWeylMap_isCPTP (d : ℕ) [NeZero d] {G : AddSubgroup (PhaseSpace d)}
    (hG : 2 ≤ Nat.card G) {p : ℝ → ℝ} {t : ℝ} (hp0 : 0 ≤ p t) (hp1 : p t ≤ 1) :
    Matrix.IsCPTP (isoWeylMap d G p t) := by
  have hsub_pos : 0 < (Nat.card G : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Nat.card G : ℝ) := by exact_mod_cast hG
    linarith
  refine weylMap_isCPTP d (fun u ↦ ?_) (sum_isoWeights d hG (p t))
  by_cases hu0 : u = 0
  · subst hu0; rw [isoWeights_zero]; exact sub_nonneg.mpr hp1
  · by_cases huG : u ∈ G
    · rw [isoWeights_of_mem_ne_zero (p t) huG hu0]
      exact div_nonneg hp0 hsub_pos.le
    · rw [isoWeights_of_not_mem (p t) huG]

/-- Spectral formula for `isoWeights d G r`: eigenvalues equal `1` on `sympDual G` and
`1 - (|G| / (|G| - 1)) * r` outside `sympDual G`. -/
theorem weylEigenvalue_isoWeights (d : ℕ) [NeZero d] {G : AddSubgroup (PhaseSpace d)}
    (hG : 2 ≤ Nat.card G) (r : ℝ) (v : PhaseSpace d) [Decidable (v ∈ sympDual G)] :
    weylEigenvalue d (isoWeights d G r) v =
      if v ∈ sympDual G then 1 else 1 - ((Nat.card G : ℂ) / ((Nat.card G : ℂ) - 1)) * (r : ℂ) := by
  classical
  rw [weylEigenvalue_eq_one_sub_sum_add d (sum_isoWeights d hG r) v]
  have hfilter : (Finset.univ.erase (0 : PhaseSpace d)).filter (fun u ↦ u ∈ G) =
      subgroupNonzeroFinset G := by
    ext u; simp [mem_subgroupNonzeroFinset, and_comm]
  have hcard : ((subgroupNonzeroFinset G).card : ℂ) = (Nat.card G : ℂ) - 1 := by
    rw [card_subgroupNonzeroFinset, Nat.cast_sub (by omega), Nat.cast_one]
  have hne : (Nat.card G : ℂ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (Nat.card G : ℝ) := by exact_mod_cast hG
    have hr : (Nat.card G : ℝ) - 1 ≠ 0 := by linarith
    exact_mod_cast hr
  have hsum1 : (∑ u ∈ Finset.univ.erase (0 : PhaseSpace d),
        (isoWeights d G r u : ℂ)) = (r : ℂ) := by
    have h1 : (∑ u ∈ Finset.univ.erase (0 : PhaseSpace d),
          (isoWeights d G r u : ℂ)) =
        ∑ u ∈ Finset.univ.erase (0 : PhaseSpace d),
          if u ∈ G then (r : ℂ) / ((Nat.card G : ℂ) - 1) else 0 := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
      split_ifs with huG
      · rw [isoWeights_of_mem_ne_zero r huG hu0]; push_cast; rfl
      · rw [isoWeights_of_not_mem r huG, Complex.ofReal_zero]
    rw [h1, ← Finset.sum_filter, hfilter, Finset.sum_const, nsmul_eq_mul, hcard,
      mul_div_cancel₀ _ hne]
  have hsum2 : (∑ u ∈ Finset.univ.erase (0 : PhaseSpace d),
        WeylHeisenberg.rootOfUnity (u.2 * v.1 - u.1 * v.2) *
          (isoWeights d G r u : ℂ)) =
      ((r : ℂ) / ((Nat.card G : ℂ) - 1)) *
        ∑ u ∈ subgroupNonzeroFinset G, WeylHeisenberg.rootOfUnity (sympInner u v) := by
    have h1 : (∑ u ∈ Finset.univ.erase (0 : PhaseSpace d),
          WeylHeisenberg.rootOfUnity (u.2 * v.1 - u.1 * v.2) *
            (isoWeights d G r u : ℂ)) =
        ∑ u ∈ Finset.univ.erase (0 : PhaseSpace d),
          if u ∈ G then ((r : ℂ) / ((Nat.card G : ℂ) - 1)) *
            WeylHeisenberg.rootOfUnity (sympInner u v) else 0 := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
      split_ifs with huG
      · rw [isoWeights_of_mem_ne_zero r huG hu0, sympInner_def]
        push_cast
        ring
      · rw [isoWeights_of_not_mem r huG, Complex.ofReal_zero, mul_zero]
    rw [h1, ← Finset.sum_filter, hfilter, ← Finset.mul_sum]
  rw [hsum1, hsum2, sum_subgroupNonzero_rootOfUnity G v]
  split_ifs with hv
  · rw [div_mul_cancel₀ _ hne]
    ring
  · field_simp [hne]
    ring

/-- Evaluation of `weylEigenvalue d (isoWeights d G r) v` for `v ∈ sympDual G`. -/
theorem weylEigenvalue_isoWeights_of_mem_sympDual (d : ℕ) [NeZero d]
    {G : AddSubgroup (PhaseSpace d)} (hG : 2 ≤ Nat.card G) (r : ℝ)
    {v : PhaseSpace d} (hv : v ∈ sympDual G) :
    weylEigenvalue d (isoWeights d G r) v = 1 := by
  classical
  rw [weylEigenvalue_isoWeights d hG r v, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hv))]

/-- Evaluation of `weylEigenvalue d (isoWeights d G r) v` for `v ∉ sympDual G`. -/
theorem weylEigenvalue_isoWeights_of_not_mem_sympDual (d : ℕ) [NeZero d]
    {G : AddSubgroup (PhaseSpace d)} (hG : 2 ≤ Nat.card G) (r : ℝ)
    {v : PhaseSpace d} (hv : v ∉ sympDual G) :
    weylEigenvalue d (isoWeights d G r) v =
      1 - ((Nat.card G : ℂ) / ((Nat.card G : ℂ) - 1)) * (r : ℂ) := by
  classical
  rw [weylEigenvalue_isoWeights d hG r v, ite_eq_right_iff.mpr (fun h ↦ False.elim (hv h))]

/-- Every subgroup `G ≤ PhaseSpace d` of cardinality at least `2` admits a phase-space element
outside its symplectic dual `sympDual G`. -/
theorem exists_not_mem_sympDual {d : ℕ} [NeZero d] {G : AddSubgroup (PhaseSpace d)}
    (hG : 2 ≤ Nat.card G) :
    ∃ v : PhaseSpace d, v ∉ sympDual G := by
  by_contra! hall
  have htop : sympDual G = ⊤ := by ext v; simp [hall v]
  have hbot : G = ⊥ := by rw [← sympDual_sympDual G, htop, sympDual_top]
  rw [hbot, Nat.card_unique] at hG
  omega

/-- Time-derivative weight vector on `PhaseSpace d` associated with `isoWeights d G (p t)`. -/
noncomputable def isoWeightsDeriv (d : ℕ) (G : AddSubgroup (PhaseSpace d)) (p' : ℝ) :
    PhaseSpace d → ℝ := by
  classical
  exact fun u ↦ if u = 0 then -p' else if u ∈ G then p' / ((Nat.card G : ℝ) - 1) else 0

/-- Definitional expansion of `isoWeightsDeriv`. -/
theorem isoWeightsDeriv_def (d : ℕ) (G : AddSubgroup (PhaseSpace d)) (p' : ℝ) :
    isoWeightsDeriv d G p' =
      (by classical
        exact fun u ↦ if u = 0 then -p' else if u ∈ G then p' / ((Nat.card G : ℝ) - 1) else 0) :=
  rfl

/-- Evaluation of `isoWeightsDeriv` at `0`. -/
@[simp]
theorem isoWeightsDeriv_zero (d : ℕ) (G : AddSubgroup (PhaseSpace d)) (p' : ℝ) :
    isoWeightsDeriv d G p' 0 = -p' := by
  classical
  simp [isoWeightsDeriv]

/-- Evaluation of `isoWeightsDeriv` at a nonzero element of `G`. -/
theorem isoWeightsDeriv_of_mem_ne_zero {d : ℕ} {G : AddSubgroup (PhaseSpace d)} (p' : ℝ)
    {u : PhaseSpace d} (huG : u ∈ G) (hu0 : u ≠ 0) :
    isoWeightsDeriv d G p' u = p' / ((Nat.card G : ℝ) - 1) := by
  classical
  simp [isoWeightsDeriv, hu0, huG]

/-- Evaluation of `isoWeightsDeriv` outside `G`. -/
theorem isoWeightsDeriv_of_not_mem {d : ℕ} {G : AddSubgroup (PhaseSpace d)} (p' : ℝ)
    {u : PhaseSpace d} (huG : u ∉ G) :
    isoWeightsDeriv d G p' u = 0 := by
  classical
  have hu0 : u ≠ 0 := fun h ↦ huG (h ▸ G.zero_mem)
  simp [isoWeightsDeriv, hu0, huG]

/-- Componentwise differentiability of `isoWeights d G (p s)` with derivative
`isoWeightsDeriv d G p'`. -/
theorem hasDerivAt_isoWeights (d : ℕ) (G : AddSubgroup (PhaseSpace d))
    {p : ℝ → ℝ} {p' t : ℝ} (hp : HasDerivAt p p' t) (u : PhaseSpace d) :
    HasDerivAt (fun s ↦ isoWeights d G (p s) u) (isoWeightsDeriv d G p' u) t := by
  by_cases hu0 : u = 0
  · subst hu0
    have hfun : (fun s ↦ isoWeights d G (p s) 0) = fun s ↦ 1 - p s :=
      funext fun s ↦ isoWeights_zero d G (p s)
    rw [hfun, isoWeightsDeriv_zero]
    convert (hasDerivAt_const t (1 : ℝ)).sub hp using 1
    simp
  · by_cases huG : u ∈ G
    · have hfun : (fun s ↦ isoWeights d G (p s) u) =
          fun s ↦ p s / ((Nat.card G : ℝ) - 1) :=
        funext fun s ↦ isoWeights_of_mem_ne_zero (p s) huG hu0
      rw [hfun, isoWeightsDeriv_of_mem_ne_zero p' huG hu0]
      exact hp.div_const _
    · have hfun : (fun s ↦ isoWeights d G (p s) u) = fun _ ↦ 0 :=
        funext fun s ↦ isoWeights_of_not_mem (p s) huG
      rw [hfun, isoWeightsDeriv_of_not_mem p' huG]
      exact hasDerivAt_const t 0

private lemma weylEigenvalue_isoWeightsDeriv (d : ℕ) [NeZero d]
    {G : AddSubgroup (PhaseSpace d)} (hG : 2 ≤ Nat.card G) (r' : ℝ) (v : PhaseSpace d)
    [Decidable (v ∈ sympDual G)] :
    weylEigenvalue d (isoWeightsDeriv d G r') v =
      if v ∈ sympDual G then 0
      else -((Nat.card G : ℂ) / ((Nat.card G : ℂ) - 1)) * (r' : ℂ) := by
  have hdiff : isoWeightsDeriv d G r' = isoWeights d G r' - isoWeights d G 0 := by
    ext u
    simp only [Pi.sub_apply]
    by_cases hu0 : u = 0
    · subst hu0; simp
    · by_cases huG : u ∈ G
      · rw [isoWeightsDeriv_of_mem_ne_zero r' huG hu0, isoWeights_of_mem_ne_zero r' huG hu0,
          isoWeights_of_mem_ne_zero 0 huG hu0, zero_div, sub_zero]
      · rw [isoWeightsDeriv_of_not_mem r' huG, isoWeights_of_not_mem r' huG,
          isoWeights_of_not_mem 0 huG, sub_zero]
  have hsub : isoWeights d G r' = isoWeightsDeriv d G r' + isoWeights d G 0 := by
    rw [hdiff, sub_add_cancel]
  have heig := congrArg (fun q ↦ weylEigenvalue d q v) hsub
  rw [weylEigenvalue_add, weylEigenvalue_isoWeights d hG r' v,
    weylEigenvalue_isoWeights d hG 0 v] at heig
  split_ifs with hv
  · simp only [hv, ↓reduceIte] at heig
    linear_combination -heig
  · simp only [hv, ↓reduceIte, Complex.ofReal_zero, mul_zero, sub_zero] at heig
    linear_combination -heig

private lemma sum_not_sympDual_rootOfUnity_neg {d : ℕ} [NeZero d]
    (G : AddSubgroup (PhaseSpace d)) {α : PhaseSpace d} (hα : α ≠ 0)
    [DecidablePred (· ∈ sympDual G)] [Decidable (α ∈ G)] :
    ∑ v ∈ Finset.univ.filter (fun v : PhaseSpace d ↦ v ∉ sympDual G),
      WeylHeisenberg.rootOfUnity (-sympInner α v) =
    if α ∈ G then -(Nat.card (sympDual G) : ℂ) else 0 := by
  classical
  let _ := Fintype.ofFinite (sympDual G)
  have huniv : ∑ v : PhaseSpace d, WeylHeisenberg.rootOfUnity (-sympInner α v) = 0 := by
    have hneg_α : -α ≠ 0 := neg_ne_zero.mpr hα
    have h1 := sum_rootOfUnity_sympInner_univ (-α)
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hneg_α h))] at h1
    simpa [sympInner_neg_left] using h1
  have hdual : (∑ v ∈ Finset.univ.filter (fun v : PhaseSpace d ↦ v ∈ sympDual G),
        WeylHeisenberg.rootOfUnity (-sympInner α v)) =
      if α ∈ G then (Nat.card (sympDual G) : ℂ) else 0 := by
    have hsub : (∑ v : sympDual G, WeylHeisenberg.rootOfUnity (sympInner v.1 (-α))) =
        ∑ v ∈ Finset.univ.filter (fun v : PhaseSpace d ↦ v ∈ sympDual G),
          WeylHeisenberg.rootOfUnity (-sympInner α v) := by
      rw [← Finset.sum_coe_sort (Finset.univ.filter fun v : PhaseSpace d ↦ v ∈ sympDual G)]
      refine Fintype.sum_equiv
        (Equiv.subtypeEquiv (Equiv.neg _) fun _ ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.neg_apply, neg_mem_iff])
        _ _ fun v ↦ ?_
      simp only [Equiv.subtypeEquiv_apply, Equiv.neg_apply, sympInner_neg_right,
        sympInner_skew v.1 α, neg_neg]
    have horth := sum_rootOfUnity_sympInner_subgroup (sympDual G) (-α)
    rw [hsub, sympDual_sympDual G, neg_mem_iff] at horth
    split_ifs at horth ⊢
    · exact horth
    · exact horth
  have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun v : PhaseSpace d ↦ v ∈ sympDual G)
    (fun v : PhaseSpace d ↦ WeylHeisenberg.rootOfUnity (-sympInner α v))
  rw [hdual, huniv] at hpart
  split_ifs at hpart ⊢
  · linear_combination hpart
  · linear_combination hpart

/-- Exact GKLS decay-rate formula for isotropic Weyl dynamical maps:
$\gamma_\alpha = -\frac{1}{|G|} \frac{\dot{\Lambda}}{\Lambda}$ for $\alpha \in G \setminus \{0\}$
and $\gamma_\alpha = 0$ for $\alpha \notin G$. -/
theorem decayRate_isoWeights (d : ℕ) [NeZero d] {G : AddSubgroup (PhaseSpace d)}
    (hG : 2 ≤ Nat.card G) (r r' : ℝ) {α : PhaseSpace d} (hα : α ≠ 0) [Decidable (α ∈ G)] :
    decayRate d (isoWeights d G r) (isoWeightsDeriv d G r') α =
      if α ∈ G then
        -(1 / (Nat.card G : ℝ)) *
          ((-((Nat.card G : ℝ) / ((Nat.card G : ℝ) - 1)) * r') /
            (1 - ((Nat.card G : ℝ) / ((Nat.card G : ℝ) - 1)) * r))
      else 0 := by
  classical
  apply Complex.ofReal_injective
  rw [ofReal_decayRate_sympInner]
  let K : ℂ := (Nat.card G : ℂ)
  let Λ : ℂ := 1 - (K / (K - 1)) * (r : ℂ)
  let Λ' : ℂ := -(K / (K - 1)) * (r' : ℂ)
  have hsum_v : (∑ v : PhaseSpace d,
        WeylHeisenberg.rootOfUnity (-sympInner α v) *
          genEigenvalue d (isoWeights d G r) (isoWeightsDeriv d G r') v) =
      (Λ' / Λ) * ∑ v ∈ Finset.univ.filter (fun v : PhaseSpace d ↦ v ∉ sympDual G),
        WeylHeisenberg.rootOfUnity (-sympInner α v) := by
    have hterm : (∑ v : PhaseSpace d,
          WeylHeisenberg.rootOfUnity (-sympInner α v) *
            genEigenvalue d (isoWeights d G r) (isoWeightsDeriv d G r') v) =
        ∑ v : PhaseSpace d,
          if v ∉ sympDual G then
            (Λ' / Λ) * WeylHeisenberg.rootOfUnity (-sympInner α v)
          else 0 := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [genEigenvalue_def, weylEigenvalue_isoWeightsDeriv d hG r' v,
        weylEigenvalue_isoWeights d hG r v]
      by_cases hv : v ∈ sympDual G
      · simp [hv]
      · simp only [hv, not_false_eq_true, ↓reduceIte]
        dsimp [Λ, Λ', K]
        ring
    rw [hterm, ← Finset.sum_filter, ← Finset.mul_sum]
  rw [hsum_v, sum_not_sympDual_rootOfUnity_neg G hα]
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hK : K ≠ 0 := by
    have : 0 < Nat.card G := by omega
    exact Nat.cast_ne_zero.mpr this.ne'
  have hK1 : K - 1 ≠ 0 := by
    have h2 : (2 : ℝ) ≤ (Nat.card G : ℝ) := by exact_mod_cast hG
    have hr : (Nat.card G : ℝ) - 1 ≠ 0 := by linarith
    dsimp [K]
    exact_mod_cast hr
  have hcard_dual : (Nat.card (sympDual G) : ℂ) = (d : ℂ) ^ 2 / K := by
    have hc := congrArg (Nat.cast : ℕ → ℂ) (card_mul_card_sympDual G)
    push_cast at hc
    exact eq_div_of_mul_eq hK (by linear_combination hc)
  split_ifs with hαG
  · rw [hcard_dual]
    push_cast
    dsimp [Λ, Λ', K]
    field_simp [hd, hK, hK1]
  · simp

/-- Simplified rational form of `decayRate_isoWeights`. -/
theorem decayRate_isoWeights_eq_div (d : ℕ) [NeZero d] {G : AddSubgroup (PhaseSpace d)}
    (hG : 2 ≤ Nat.card G) (r r' : ℝ) {α : PhaseSpace d} (hα : α ≠ 0) [Decidable (α ∈ G)] :
    decayRate d (isoWeights d G r) (isoWeightsDeriv d G r') α =
      if α ∈ G then r' / (((Nat.card G : ℝ) - 1) - (Nat.card G : ℝ) * r) else 0 := by
  rw [decayRate_isoWeights d hG r r' hα]
  split_ifs with hαG
  · have hK : (Nat.card G : ℝ) ≠ 0 := by
      have : 0 < Nat.card G := by omega
      exact Nat.cast_ne_zero.mpr this.ne'
    have hK1 : (Nat.card G : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (Nat.card G : ℝ) := by exact_mod_cast hG
      linarith
    by_cases hden : ((Nat.card G : ℝ) - 1) - (Nat.card G : ℝ) * r = 0
    · have hden' : 1 - ((Nat.card G : ℝ) / ((Nat.card G : ℝ) - 1)) * r = 0 := by
        field_simp [hK1]
        linarith
      rw [hden, hden', div_zero, div_zero, mul_zero]
    · have hden' : 1 - ((Nat.card G : ℝ) / ((Nat.card G : ℝ) - 1)) * r ≠ 0 := by
        intro h0
        apply hden
        have h1 : ((Nat.card G : ℝ) - 1) *
            (1 - ((Nat.card G : ℝ) / ((Nat.card G : ℝ) - 1)) * r) = 0 := by rw [h0, mul_zero]
        field_simp [hK1] at h1
        linarith
      field_simp [hK, hK1, hden, hden']
  · rfl

/-- Evaluation of `decayRate_isoWeights` for `α ∈ G` (`α ≠ 0`). -/
theorem decayRate_isoWeights_of_mem (d : ℕ) [NeZero d] {G : AddSubgroup (PhaseSpace d)}
    (hG : 2 ≤ Nat.card G) (r r' : ℝ) {α : PhaseSpace d} (hα : α ≠ 0) (hαG : α ∈ G) :
    decayRate d (isoWeights d G r) (isoWeightsDeriv d G r') α =
      -(1 / (Nat.card G : ℝ)) *
        ((-((Nat.card G : ℝ) / ((Nat.card G : ℝ) - 1)) * r') /
          (1 - ((Nat.card G : ℝ) / ((Nat.card G : ℝ) - 1)) * r)) := by
  classical
  rw [decayRate_isoWeights d hG r r' hα, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hαG))]

/-- Vanishing of `decayRate_isoWeights` outside `G` (`α ≠ 0`, `α ∉ G`). -/
theorem decayRate_isoWeights_of_not_mem (d : ℕ) [NeZero d] {G : AddSubgroup (PhaseSpace d)}
    (hG : 2 ≤ Nat.card G) (r r' : ℝ) {α : PhaseSpace d} (hα : α ≠ 0) (hαG : α ∉ G) :
    decayRate d (isoWeights d G r) (isoWeightsDeriv d G r') α = 0 := by
  classical
  rw [decayRate_isoWeights d hG r r' hα, ite_eq_right_iff.mpr (fun h ↦ False.elim (hαG h))]

/-- Exponential mixing-parameter trajectory $p(t) = \frac{K - 1}{K}(1 - e^{-ct})$ for isotropic
Weyl semigroups associated with subgroups of order $K$. -/
noncomputable def isoSemigroupParam (K : ℕ) (c t : ℝ) : ℝ :=
  ((K : ℝ) - 1) / (K : ℝ) * (1 - Real.exp (-c * t))

/-- Definitional expansion of `isoSemigroupParam`. -/
theorem isoSemigroupParam_def (K : ℕ) (c t : ℝ) :
    isoSemigroupParam K c t = ((K : ℝ) - 1) / (K : ℝ) * (1 - Real.exp (-c * t)) := rfl

/-- At `t = 0`, `isoSemigroupParam K c 0 = 0`. -/
@[simp]
theorem isoSemigroupParam_zero (K : ℕ) (c : ℝ) :
    isoSemigroupParam K c 0 = 0 := by
  simp [isoSemigroupParam]

private noncomputable def isoSemigroupParamDeriv (K : ℕ) (c t : ℝ) : ℝ :=
  ((K : ℝ) - 1) / (K : ℝ) * (c * Real.exp (-c * t))

private lemma hasDerivAt_isoSemigroupParam (K : ℕ) (c t : ℝ) :
    HasDerivAt (fun s ↦ isoSemigroupParam K c s) (isoSemigroupParamDeriv K c t) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ -c * s) (-c) t := by
    simpa using (hasDerivAt_id t).const_mul (-c)
  have h2 : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-c * s)) (c * Real.exp (-c * t)) t := by
    convert (hasDerivAt_const t (1 : ℝ)).sub h1.exp using 1
    ring
  simpa [isoSemigroupParam, isoSemigroupParamDeriv] using h2.const_mul (((K : ℝ) - 1) / (K : ℝ))

/-- Exact QDS exponential representation of `isoWeylMap d G (isoSemigroupParam (Nat.card G) c) t`
for any `c, t : ℝ` when `2 ≤ Nat.card G`. -/
theorem isoWeylMap_eq_superopExp (d : ℕ) [NeZero d]
    {G : AddSubgroup (PhaseSpace d)} (hG : 2 ≤ Nat.card G) (c t : ℝ)
    [DecidablePred (· ∈ G)] :
    isoWeylMap d G (isoSemigroupParam (Nat.card G) c) t =
      Matrix.superopExp t
        (weylGenerator d (fun α ↦ if α ∈ G ∧ α ≠ 0 then c / (Nat.card G : ℝ) else 0)) := by
  classical
  let γ : PhaseSpace d → ℝ := fun α ↦ if α ∈ G ∧ α ≠ 0 then c / (Nat.card G : ℝ) else 0
  let ℒ := weylGenerator d γ
  have hK : (Nat.card G : ℂ) ≠ 0 := by
    have : 0 < Nat.card G := by omega
    exact Nat.cast_ne_zero.mpr this.ne'
  have hK1 : (Nat.card G : ℂ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (Nat.card G : ℝ) := by exact_mod_cast hG
    have hr : (Nat.card G : ℝ) - 1 ≠ 0 := by linarith
    exact_mod_cast hr
  apply (weylOpBasis d).ext
  intro v
  rw [weylOpBasis_apply, isoWeylMap_def, weylMap_apply_weylOp,
    weylEigenvalue_isoWeights d hG (isoSemigroupParam (Nat.card G) c t) v]
  have hℒv : ℒ (weylOp d v) =
      (if v ∈ sympDual G then (0 : ℂ) else -(c : ℂ)) • weylOp d v := by
    rw [weylGenerator_apply_weylOp]
    congr 1
    have hsum : (∑ α ∈ Finset.univ.erase (0 : PhaseSpace d),
          (γ α : ℂ) * (WeylHeisenberg.rootOfUnity (α.2 * v.1 - α.1 * v.2) - 1)) =
        ∑ α ∈ Finset.univ.erase (0 : PhaseSpace d),
          if α ∈ G then ((c : ℂ) / (Nat.card G : ℂ)) *
            (WeylHeisenberg.rootOfUnity (sympInner α v) - 1) else 0 := by
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      have hα0 : α ≠ 0 := (Finset.mem_erase.mp hα).1
      split_ifs with hαG
      · dsimp [γ]
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨hαG, hα0⟩)), sympInner_def]
        push_cast
        rfl
      · dsimp [γ]
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hαG h.1)), Complex.ofReal_zero, zero_mul]
    have hfilter : (Finset.univ.erase (0 : PhaseSpace d)).filter (fun α ↦ α ∈ G) =
        subgroupNonzeroFinset G := by
      ext α; simp [mem_subgroupNonzeroFinset, and_comm]
    have hcard : ((subgroupNonzeroFinset G).card : ℂ) = (Nat.card G : ℂ) - 1 := by
      rw [card_subgroupNonzeroFinset, Nat.cast_sub (by omega), Nat.cast_one]
    rw [hsum, ← Finset.sum_filter, hfilter, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, mul_one, hcard, sum_subgroupNonzero_rootOfUnity G v]
    split_ifs with hv
    · simp
    · have hnum : (-1 : ℂ) - ((Nat.card G : ℂ) - 1) = -(Nat.card G : ℂ) := by ring
      rw [hnum]
      field_simp [hK]
  rw [Matrix.superopExp_apply_of_eq_smul hℒv t]
  split_ifs with hv
  · simp
  · congr 1
    dsimp [isoSemigroupParam]
    push_cast
    field_simp [hK, hK1]
    ring

/-- For `0 ≤ c` and `2 ≤ Nat.card G`, `isoWeylMap d G (isoSemigroupParam (Nat.card G) c)` is a
Markovian semigroup. -/
theorem isMarkovianSemigroup_isoWeylMap_of_nonneg (d : ℕ) [NeZero d]
    {G : AddSubgroup (PhaseSpace d)} (hG : 2 ≤ Nat.card G) {c : ℝ} (hc : 0 ≤ c) :
    IsMarkovianSemigroup (isoWeylMap d G (isoSemigroupParam (Nat.card G) c)) := by
  classical
  let γ : PhaseSpace d → ℝ := fun α ↦ if α ∈ G ∧ α ≠ 0 then c / (Nat.card G : ℝ) else 0
  have hγ : ∀ α ≠ 0, 0 ≤ γ α := by
    intro α _
    dsimp [γ]
    split_ifs
    · exact div_nonneg hc (Nat.cast_nonneg _)
    · exact le_rfl
  have heq : isoWeylMap d G (isoSemigroupParam (Nat.card G) c) =
      fun t ↦ Matrix.superopExp t (weylGenerator d γ) :=
    funext fun t ↦ isoWeylMap_eq_superopExp d hG c t
  rw [heq]
  exact isMarkovianSemigroup_superopExp (isQDSGenerator_weylGenerator d hγ)

/-- For `0 ≤ c` and `2 ≤ Nat.card G`, the isotropic weight trajectory associated with
`isoSemigroupParam (Nat.card G) c` is Weyl-Markovian (all nonzero GKLS decay rates are
nonnegative). -/
theorem isWeylMarkovian_isoWeylMap_of_nonneg (d : ℕ) [NeZero d]
    {G : AddSubgroup (PhaseSpace d)} (hG : 2 ≤ Nat.card G) {c : ℝ} (hc : 0 ≤ c) :
    IsWeylMarkovian d (fun t ↦ isoWeights d G (isoSemigroupParam (Nat.card G) c t)) := by
  classical
  let p : ℝ → ℝ := isoSemigroupParam (Nat.card G) c
  let p' : ℝ → ℝ := isoSemigroupParamDeriv (Nat.card G) c
  rw [isWeylMarkovian_iff_of_hasDerivAt d
    (p' := fun t u ↦ isoWeightsDeriv d G (p' t) u)
    (fun t _ u ↦ hasDerivAt_isoWeights d G (hasDerivAt_isoSemigroupParam (Nat.card G) c t) u)]
  intro t _ α hα
  rw [decayRate_isoWeights_eq_div d hG (p t) (p' t) hα]
  split_ifs with hαG
  · have hK : (Nat.card G : ℝ) ≠ 0 := by
      have : 0 < Nat.card G := by omega
      exact Nat.cast_ne_zero.mpr this.ne'
    have hK1_pos : 0 < (Nat.card G : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (Nat.card G : ℝ) := by exact_mod_cast hG
      linarith
    have hden : ((Nat.card G : ℝ) - 1) - (Nat.card G : ℝ) * p t =
        ((Nat.card G : ℝ) - 1) * Real.exp (-c * t) := by
      dsimp [p, isoSemigroupParam]
      field_simp [hK]
      ring
    have hnum : p' t = (((Nat.card G : ℝ) - 1) / (Nat.card G : ℝ)) * c * Real.exp (-c * t) := by
      dsimp [p', isoSemigroupParamDeriv]
      ring
    have hexp_ne : Real.exp (-c * t) ≠ 0 := Real.exp_ne_zero _
    rw [hden, hnum]
    have hrate : (((Nat.card G : ℝ) - 1) / (Nat.card G : ℝ)) * c * Real.exp (-c * t) /
        (((Nat.card G : ℝ) - 1) * Real.exp (-c * t)) = c / (Nat.card G : ℝ) := by
      field_simp [hK, hK1_pos.ne', hexp_ne]
    rw [hrate]
    exact div_nonneg hc (Nat.cast_nonneg _)
  · exact le_rfl

private lemma weylMap_isoWeights_zero (d : ℕ) [NeZero d] (G : AddSubgroup (PhaseSpace d)) :
    weylMap d (isoWeights d G 0) = LinearMap.id := by
  ext ρ i j
  rw [weylMap_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : PhaseSpace d)),
    isoWeights_zero, sub_zero, Complex.ofReal_one, one_smul, weylOp_zero,
    Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul]
  have hzero : (∑ u ∈ Finset.univ.erase (0 : PhaseSpace d),
        (isoWeights d G 0 u : ℂ) • (weylOp d u * ρ * (weylOp d u)ᴴ)) = 0 := by
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
    by_cases huG : u ∈ G
    · rw [isoWeights_of_mem_ne_zero 0 huG hu0, zero_div, Complex.ofReal_zero, zero_smul]
    · rw [isoWeights_of_not_mem 0 huG, Complex.ofReal_zero, zero_smul]
  rw [hzero, add_zero, LinearMap.id_apply]

/-- Necessary and sufficient condition for differentiable isotropic Weyl dynamical maps to form a
Markovian semigroup: $p(t) = \frac{|G| - 1}{|G|}(1 - e^{-ct})$ for some $c \ge 0$. -/
theorem isoWeylMap_semigroup_iff (d : ℕ) [NeZero d]
    {G : AddSubgroup (PhaseSpace d)} (hG : 2 ≤ Nat.card G)
    {p p' : ℝ → ℝ} (hp : ∀ t : ℝ, 0 ≤ t → HasDerivAt p (p' t) t) :
    IsMarkovianSemigroup (isoWeylMap d G p) ↔
      ∃ c : ℝ, 0 ≤ c ∧ ∀ t : ℝ, 0 ≤ t → p t = isoSemigroupParam (Nat.card G) c t := by
  classical
  constructor
  · intro hmark
    obtain ⟨v₀, hv₀⟩ := exists_not_mem_sympDual hG
    let K : ℝ := (Nat.card G : ℝ)
    have hK_pos : 0 < K := by
      have : 0 < Nat.card G := by omega
      exact Nat.cast_pos.mpr this
    have hK1_pos : 0 < K - 1 := by
      have h2 : (2 : ℝ) ≤ (Nat.card G : ℝ) := by exact_mod_cast hG
      dsimp [K]
      linarith
    let Λ : ℝ → ℝ := fun t ↦ 1 - (K / (K - 1)) * p t
    let Λ' : ℝ → ℝ := fun t ↦ -(K / (K - 1)) * p' t
    have heig (t : ℝ) : weylEigenvalue d (isoWeights d G (p t)) v₀ = (Λ t : ℂ) := by
      rw [weylEigenvalue_isoWeights d hG (p t) v₀,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hv₀ h))]
      dsimp [Λ, K]
      push_cast
      rfl
    have hΛ0 : Λ 0 = 1 := by
      have hid := congrArg (fun Φ ↦ Φ (weylOp d v₀)) hmark.1.1
      change isoWeylMap d G p 0 (weylOp d v₀) = weylOp d v₀ at hid
      rw [isoWeylMap_def, weylMap_apply_weylOp, heig 0] at hid
      have hsub : ((Λ 0 : ℂ) - 1) • weylOp d v₀ = 0 := by
        rw [sub_smul, one_smul, hid, sub_self]
      have hC : (Λ 0 : ℂ) = 1 :=
        sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (weylOp_ne_zero d v₀))
      exact Complex.ofReal_injective (by simpa using hC)
    have hΛ_add (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) : Λ (s + t) = Λ s * Λ t := by
      have hcomp := congrArg (fun Φ ↦ Φ (weylOp d v₀)) (hmark.1.2 s t hs ht)
      change isoWeylMap d G p (s + t) (weylOp d v₀) =
        isoWeylMap d G p s (isoWeylMap d G p t (weylOp d v₀)) at hcomp
      simp only [isoWeylMap_def, weylMap_apply_weylOp, map_smul, smul_smul, heig] at hcomp
      have hsub : ((Λ (s + t) : ℂ) - (Λ s : ℂ) * (Λ t : ℂ)) • weylOp d v₀ = 0 := by
        rw [sub_smul, hcomp, mul_comm, sub_self]
      have hC : (Λ (s + t) : ℂ) = (Λ s : ℂ) * (Λ t : ℂ) :=
        sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (weylOp_ne_zero d v₀))
      exact Complex.ofReal_injective (by simpa using hC)
    have hΛ_deriv (t : ℝ) (ht : 0 ≤ t) : HasDerivAt Λ (Λ' t) t := by
      convert (hasDerivAt_const t (1 : ℝ)).sub ((hp t ht).const_mul (K / (K - 1))) using 1
      dsimp [Λ']
      ring
    have hΛ_ode (t : ℝ) (ht : 0 ≤ t) : Λ' t = Λ t * Λ' 0 := by
      have h1 : HasDerivAt (fun s ↦ Λ (t + s)) (Λ' t) 0 := by
        convert (hΛ_deriv (t + 0) (by linarith)).comp (0 : ℝ)
          ((hasDerivAt_id (0 : ℝ)).const_add t) using 1
        · ext s; simp
        · simp
      have h2 : HasDerivAt (fun s ↦ Λ t * Λ s) (Λ t * Λ' 0) 0 :=
        (hΛ_deriv 0 le_rfl).const_mul (Λ t)
      have h1' : HasDerivWithinAt (fun s ↦ Λ (t + s)) (Λ t * Λ' 0) (Set.Ici 0) 0 :=
        h2.hasDerivWithinAt.congr_of_eventuallyEq
          (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦ hΛ_add t s ht hs)
          (by rw [add_zero, hΛ0, mul_one])
      exact (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ h1.hasDerivWithinAt h1'
    let c : ℝ := -Λ' 0
    have hΛ_exp (t : ℝ) (ht : 0 ≤ t) : Λ t = Real.exp (-c * t) := by
      let g : ℝ → ℝ := fun s ↦ Λ s * Real.exp (c * s)
      have hg_deriv (s : ℝ) (hs : 0 ≤ s) : HasDerivAt g 0 s := by
        have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (c * r)) (c * Real.exp (c * s)) s := by
          convert ((hasDerivAt_id s).const_mul c).exp using 1
          · ext r; simp
          · simp [mul_comm]
        convert (hΛ_deriv s hs).mul hexp using 1
        rw [hΛ_ode s hs]
        dsimp [c]
        ring
      have hnorm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
        (fun s hs ↦ (hg_deriv s hs).hasDerivWithinAt) (fun _ _ ↦ by simp)
        (convex_Ici 0) (Set.mem_Ici.mpr le_rfl) ht
      simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm
      have hg0 : g 0 = 1 := by simp [g, hΛ0]
      have hgt : Λ t * Real.exp (c * t) = 1 := hnorm.trans hg0
      calc Λ t = (Λ t * Real.exp (c * t)) * Real.exp (-c * t) := by
            rw [mul_assoc, ← Real.exp_add]
            simp
        _ = Real.exp (-c * t) := by rw [hgt, one_mul]
    have hpeq (t : ℝ) (ht : 0 ≤ t) : p t = isoSemigroupParam (Nat.card G) c t := by
      have h1 : 1 - (K / (K - 1)) * p t = Real.exp (-c * t) := hΛ_exp t ht
      dsimp [isoSemigroupParam]
      change p t = ((K - 1) / K) * (1 - Real.exp (-c * t))
      field_simp [hK_pos.ne', hK1_pos.ne'] at h1 ⊢
      linarith
    have hc_nonneg : 0 ≤ c := by
      obtain ⟨u₀, hu₀⟩ := subgroupNonzeroFinset_nonempty hG
      obtain ⟨hu₀G, hu₀0⟩ := mem_subgroupNonzeroFinset.mp hu₀
      have hw_nonneg :=
        ((weylMap_isCPTP_iff d (isoWeights d G (p 1))).mp (hmark.2 1 zero_le_one)).1 u₀
      rw [isoWeights_of_mem_ne_zero (p 1) hu₀G hu₀0] at hw_nonneg
      have hp1_nonneg : 0 ≤ p 1 := nonneg_of_mul_nonneg_left hw_nonneg (inv_pos.mpr hK1_pos)
      rw [hpeq 1 zero_le_one] at hp1_nonneg
      dsimp [isoSemigroupParam] at hp1_nonneg
      have hfac_pos : 0 < ((K - 1) / K) := div_pos hK1_pos hK_pos
      have hexp_le : Real.exp (-c) ≤ 1 := by
        have h1 : 0 ≤ 1 - Real.exp (-c * 1) :=
          nonneg_of_mul_nonneg_right hp1_nonneg hfac_pos
        rw [mul_one] at h1
        linarith
      have hneg_le : -c ≤ 0 := Real.exp_le_one_iff.mp hexp_le
      linarith
    exact ⟨c, hc_nonneg, hpeq⟩
  · rintro ⟨c, hc, hpeq⟩
    have hsemi := isMarkovianSemigroup_isoWeylMap_of_nonneg d hG hc
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have h0 : isoWeylMap d G p 0 = isoWeylMap d G (isoSemigroupParam (Nat.card G) c) 0 := by
        simp [isoWeylMap_def, hpeq 0 le_rfl]
      rw [h0, hsemi.1.1]
    · intro s t hs ht
      have hst : isoWeylMap d G p (s + t) =
          isoWeylMap d G (isoSemigroupParam (Nat.card G) c) (s + t) := by
        simp [isoWeylMap_def, hpeq (s + t) (add_nonneg hs ht)]
      have hs' : isoWeylMap d G p s = isoWeylMap d G (isoSemigroupParam (Nat.card G) c) s := by
        simp [isoWeylMap_def, hpeq s hs]
      have ht' : isoWeylMap d G p t = isoWeylMap d G (isoSemigroupParam (Nat.card G) c) t := by
        simp [isoWeylMap_def, hpeq t ht]
      rw [hst, hs', ht', hsemi.1.2 s t hs ht]
    · intro t ht
      have ht' : isoWeylMap d G p t = isoWeylMap d G (isoSemigroupParam (Nat.card G) c) t := by
        simp [isoWeylMap_def, hpeq t ht]
      rw [ht']
      exact hsemi.2 t ht

/-- Characterization of nontrivial differentiable isotropic Markovian semigroups:
$\mathcal{E}_{\mathrm{iso}}(t)$ is a Markovian semigroup with $\mathcal{E}_{\mathrm{iso}}(t) \neq
\mathrm{id}$ for some $t > 0$ if and only if $p(t) = \frac{|G| - 1}{|G|}(1 - e^{-ct})$ for some
$c > 0$. -/
theorem isoWeylMap_nontrivial_semigroup_iff (d : ℕ) [NeZero d]
    {G : AddSubgroup (PhaseSpace d)} (hG : 2 ≤ Nat.card G)
    {p p' : ℝ → ℝ} (hp : ∀ t : ℝ, 0 ≤ t → HasDerivAt p (p' t) t) :
    (IsMarkovianSemigroup (isoWeylMap d G p) ∧
        ∃ t : ℝ, 0 < t ∧ isoWeylMap d G p t ≠ LinearMap.id) ↔
      ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 ≤ t → p t = isoSemigroupParam (Nat.card G) c t := by
  classical
  constructor
  · rintro ⟨hmark, t₁, ht₁, hne⟩
    obtain ⟨c, hc0, hpeq⟩ := (isoWeylMap_semigroup_iff d hG hp).mp hmark
    refine ⟨c, ?_, hpeq⟩
    by_contra! hcle
    have hc_eq : c = 0 := le_antisymm hcle hc0
    have hp1 : p t₁ = 0 := by rw [hpeq t₁ ht₁.le, hc_eq]; simp [isoSemigroupParam]
    apply hne
    rw [isoWeylMap_def, hp1, weylMap_isoWeights_zero]
  · rintro ⟨c, hc, hpeq⟩
    refine ⟨(isoWeylMap_semigroup_iff d hG hp).mpr ⟨c, hc.le, hpeq⟩, 1, zero_lt_one, ?_⟩
    obtain ⟨v₀, hv₀⟩ := exists_not_mem_sympDual hG
    intro hid
    have hact := congrArg (fun Φ ↦ Φ (weylOp d v₀)) hid
    change isoWeylMap d G p 1 (weylOp d v₀) = weylOp d v₀ at hact
    rw [isoWeylMap_def, hpeq 1 zero_le_one, weylMap_apply_weylOp,
      weylEigenvalue_isoWeights d hG (isoSemigroupParam (Nat.card G) c 1) v₀,
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hv₀ h))] at hact
    have hK : (Nat.card G : ℂ) ≠ 0 := by
      have : 0 < Nat.card G := by omega
      exact Nat.cast_ne_zero.mpr this.ne'
    have hK1 : (Nat.card G : ℂ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (Nat.card G : ℝ) := by exact_mod_cast hG
      have hr : (Nat.card G : ℝ) - 1 ≠ 0 := by linarith
      exact_mod_cast hr
    have heig : (1 - ((Nat.card G : ℂ) / ((Nat.card G : ℂ) - 1)) *
        ((isoSemigroupParam (Nat.card G) c 1 : ℝ) : ℂ)) = (Real.exp (-c) : ℂ) := by
      dsimp [isoSemigroupParam]
      push_cast
      field_simp [hK, hK1]
      ring
    rw [heig] at hact
    have hsub : ((Real.exp (-c) : ℂ) - 1) • weylOp d v₀ = 0 := by
      rw [sub_smul, one_smul, hact, sub_self]
    have hC : (Real.exp (-c) : ℂ) = 1 :=
      sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (weylOp_ne_zero d v₀))
    have hexp1 : Real.exp (-c) = 1 := Complex.ofReal_injective (by simpa using hC)
    have hneg0 : -c = 0 := Real.exp_injective (hexp1.trans Real.exp_zero.symm)
    linarith

end IsotropicWeylMaps

end Papers.arxiv_2605_23852

